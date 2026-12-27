import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948911951883) (lf 855768595756744730) (lf 90117)) (node (lf 127005875298467) (lf 864785690750566444) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1035945568885194824) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 138001998348358) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 1035913683047514136) (lf 972878686393663536) (lf 1663115)) (node (lf 11879702699) (lf 918839882200645684) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748167) (lf 1117015860944044122) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 855766396733407240) (lf 3260685) (lf 3260685))) (node (node (lf 83418980840616371656237060) (lf 1026932871938015256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136352328261814) (lf 1117024657037197364) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375433) (lf 909834881834975240) (lf 3375433) (lf 3375433))) (node (node (lf 120956816408724) (lf 954848888547131420) (lf 120956816408724) (lf 120956816408724)) (node (lf 97926090784102505085681668) (lf 1035945568885194810) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 925799) (lf 134703328296992) (lf 925799) (lf 925799)) (node (lf 3383707) (lf 7231817312605183361044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 7114014727) (lf 107764488110112) (lf 1138823)) (node (lf 401417) (lf 864785694911365164) (lf 401417) (lf 401417)) (node (lf 7449862223) (lf 125352782102600) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 1103500669115629636) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046286980775231620) (lf 112155286732824) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 7114129460) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1035953267077333092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 90162369658888) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279781031942) (lf 123151745499160) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 100061598515254) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 1103490770289606676) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359063) (lf 6272559594774731063308) (lf 3359063) (lf 3359063))) (node (node (lf 12819095707) (lf 963856087936204828) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 1080989262411497530) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 138001058660388) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 4832034827) (lf 6125057704176870785044) (lf 4832034827) (lf 4832034827)))) (node (node (node (lf 1409392645) (lf 117657073041494) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 94569476931722) (lf 963864884297777196) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 2056429) (lf 1130534362850115672) (lf 2056429) (lf 2056429))) (node (node (lf 783713206245867654) (lf 4832313368) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 3959873587) (lf 1117009263874179124) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 138000118136840) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260711) (lf 972867685371379720) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 136347495776280) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935550638) (lf 100064014712886) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1130511268676403222) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 7969687071156861091852) (lf 3440993) (lf 3440993))) (node (node (lf 87046201075363972785569808) (lf 9150548916650155622428) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964745) (lf 1035933474257174592) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 1130507971215212582) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235573788) (lf 7305793440084505690132) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 909828290939273254) (lf 1237127)) (node (lf 792728653582860428) (lf 954863182198259764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 1035945568885227606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 747678904554258440) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 1116998268757737496) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1035951066443415604) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007638) (lf 1130484879725854732) (lf 136354476007638) (lf 136354476007638)) (node (lf 3424567) (lf 999892582073188360) (lf 3424567) (lf 3424567))) (node (node (lf 87421711769747) (lf 864776894657495068) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 6040387642) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1130511268944838682) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 7305703363693911605260) (lf 3342703) (lf 3342703))) (node (node (lf 6778298403) (lf 94561892728876) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385855918090) (lf 1116998268758081600) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947)) (node (lf 1116987274916986924) (lf 7969732112650693017622) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548871) (lf 100059450884107) (lf 7969732114849716273178) (lf 548871)) (node (lf 1035927981061849222) (lf 94564040261676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480325) (lf 126450683035720) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 138004682702958) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 94561490010136) (lf 999903583229689918) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1035933474257109044) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 126452293746778) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 972859988789870600) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 116554273030168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959775259) (lf 100060390441014) (lf 3959775259) (lf 3959775259)) (node (lf 69825364418639) (lf 1103464382010146836) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260747) (lf 909835981346619400) (lf 3260747) (lf 3260747))) (node (node (lf 1302559) (lf 1080949679992553500) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 126450683035706) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121098341) (lf 138002265882656) (lf 8121098341) (lf 8121098341)) (node (lf 3539327) (lf 8781343814799604269076) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204363) (lf 136347495383051) (lf 891820483057057824) (lf 1204363)) (node (lf 58827026571307) (lf 1008900880974020652) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079569) (lf 126452293746760) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 1130534361507938372) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 123151745187864) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 112156226453556) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 136347898544234) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522841) (lf 107756703186952) (lf 3522841) (lf 3522841))) (node (node (lf 819742003734659206) (lf 8456454168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 7822338321638029361206) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321437) (lf 1130534358286712852) (lf 15101321437) (lf 15101321437)) (node (lf 3227993) (lf 7231790286609372577804) (lf 3227993) (lf 3227993))) (node (node (lf 14966841503) (lf 1116978477548503068) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1117019159478976570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 1103490771363348516) (lf 16175177957) (lf 16175177957)) (node (lf 6039994379) (lf 8191093040436098662420) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 4630814725) (lf 1080981567373705302) (lf 8191237164420267802660) (lf 4630814725)) (node (lf 26941055131661) (lf 963864886713696300) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1008918475173527628) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 76967961526280) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 6040272920) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1035945568885194804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769369) (lf 16845832200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244331) (lf 101166210138120) (lf 3244331) (lf 3244331))) (node (node (lf 10330573015638421438472) (lf 774704901304713244) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015575691422) (lf 918839882200645690) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909316706469) (lf 1103500666028621846) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 855760899175350284) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 85770363420700) (lf 2886000675) (lf 2886000675)) (node (lf 4899512329) (lf 8265096213702441074752) (lf 4899512329) (lf 4899512329)) (node (lf 110621361578709332299202606) (lf 1130514568285077542) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 85771235835932) (lf 8191246162823429537812) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1677860873) (lf 126452897923174) (lf 7305766428382346068006) (lf 1677860873)) (node (lf 1062946280693858444) (lf 1080963973643681844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 8412724221582542372950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 882786895388639240) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 117653516124184) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 123153758814260) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 134699569905676) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 891809487940616200) (lf 3277119) (lf 3277119))) (node (node (lf 85772310036618) (lf 1008892084880834588) (lf 85772310036618) (lf 85772310036618)) (node (lf 14161584323) (lf 7114129466) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1130522264061280282) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 675621310113693716) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 963864884029063212) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 112157300195400) (lf 112163810721930) (lf 112163810721930)) (node (lf 679987) (lf 1130511270421233712) (lf 679987) (lf 679987)) (node (lf 9060286516) (lf 7969741119849947774998) (lf 9060286516) (lf 9060286516))))) (node (node (node (node (lf 548883) (lf 116553870163979) (lf 882795691481792544) (lf 548883)) (node (lf 2617548809) (lf 1080958476085575724) (lf 2617548809) (lf 2617548809)) (node (lf 121509793800333) (lf 1026943867054456904) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 1130514569895690302) (lf 2007253) (lf 2007253))) (node (node (lf 95118293049477) (lf 94564040146968) (lf 972888582535184458) (lf 95118293049477)) (node (lf 16040452263) (lf 105561572507700) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 8486529217773582450784) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 738675003700232200) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747780) (lf 1080980466318344216) (lf 116558702747780) (lf 116558702747780)) (node (lf 483373) (lf 1116992771199549494) (lf 483373) (lf 483373)) (node (lf 123710025162911) (lf 1103472078591655956) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457357) (lf 972888576092618760) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 864776896402423836) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1026943867054456890) (lf 125908377182341) (lf 125908377182341)) (node (lf 991333) (lf 134706147213344) (lf 991333) (lf 991333)) (node (lf 9060122648) (lf 101165002129428) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1597587) (lf 123154362794056) (lf 999917870841004064) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1080958476085690412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429389968) (lf 131949851967560) (lf 131956429389968) (lf 131956429389968)) (node (lf 16577650871) (lf 1130525565549002822) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187975) (lf 131948911951896) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 1117004865827602484) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348761) (lf 137998641561608) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 122052099178504) (lf 3277083) (lf 3277083))) (node (node (lf 7896026205551422750854) (lf 1080987063388209176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705583) (lf 918834387998048310) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 8191020978444014092300) (lf 3440987) (lf 3440987))) (node (node (lf 53330676293661) (lf 7896161312436369653788) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661100425350) (lf 8456585274) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676909) (lf 1103500666968145956) (lf 15906676909) (lf 15906676909)) (node (lf 9060565016) (lf 7453232284685629177876) (lf 9060565016) (lf 9060565016)))) (node (node (node (lf 11074183301) (lf 126453166162010) (lf 828759099599880230) (lf 11074183301)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8486466160781729382484) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 792710503452475400) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456909) (lf 7114014744) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 117656200593460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103972048137830297584074776) (lf 134703462531080) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3522861) (lf 909818389160312840) (lf 3522861) (lf 3522861))) (node (node (lf 50029725442067) (lf 7822194192156302082076) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 1026926274868150330) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099004218327990436) (lf 137999044313114) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3441003) (lf 7305649320498383061004) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 50033081294923) (lf 105561572720704) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108085422) (lf 1130534359494672422) (lf 16108085422) (lf 16108085422)) (node (lf 94561490010123) (lf 738672804677025814) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1138699) (lf 774704900767711256) (lf 8191246172719034187814) (lf 1138699)) (node (lf 4228259887) (lf 6040272948) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1026938371241181270) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 999880487445102600) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 126450682888216) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1117018059967332404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130496974353940492) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 108863999754248) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 1080949679992504348) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 112156226453562) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 137999715434528) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 1035922479140732972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199620) (lf 1026937269984591944) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007267) (lf 1103500667773452336) (lf 2007267) (lf 2007267)) (node (lf 117653515960331) (lf 972878684648833046) (lf 117653515960331) (lf 117653515960331))))) (node (node (node (node (lf 1138821) (lf 9328869434) (lf 891803990382395424) (lf 1138821)) (node (lf 319497) (lf 7527136367765052981292) (lf 319497) (lf 319497)) (node (lf 6375989323) (lf 1035953265466703944) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 100059182432280) (lf 8191246189211708604484) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 6040387636) (lf 4362477615) (lf 4362477615)) (node (lf 8191327264458147414166) (lf 123153758896224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 891797393312530440) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 1035945568885194776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532509) (lf 864791190053584950) (lf 532509) (lf 532509)) (node (lf 123160269340830) (lf 1130500273425743892) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424597) (lf 5682263784414951669772) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 8855301932278463594524) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 1117015860944044090) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 925769) (lf 1103475378200330276) (lf 925769) (lf 925769)) (node (lf 3892510731) (lf 909808493555613716) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 7969741127546529169444) (lf 872488965)) (node (lf 96218878664867) (lf 8855355984270085161004) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 954875279644983372) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 1130525565817438282) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433739) (lf 954863182198259736) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 1026937269984591924) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 16844587016) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 101166075904008) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 1117018059967332376) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 8486529194683838267446) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 134702523662358) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 8855392004271011168284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933166964805) (lf 954868679756546112) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 1130496976098770982) (lf 62129856929895) (lf 62129856929895)) (node (lf 9060728856) (lf 8191147083631627206676) (lf 9060728856) (lf 9060728856)))) (node (node (node (lf 73735) (lf 9329164378) (lf 8191147093527231856678) (lf 73735)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 1117009263874228308) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 675621309442588680) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 1026926274868150296) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 131948912263220) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 138003205521416) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473717) (lf 792726996127137800) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 8855211860285916020764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 105561572507706) (lf 12953567408) (lf 12953567408)) (node (lf 7449927751) (lf 1130500273828397082) (lf 7449927751) (lf 7449927751)) (node (lf 3211631) (lf 828753600296828940) (lf 3211631) (lf 3211631))) (node (node (lf 12013887651) (lf 85770363551772) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 9150593972437638709312) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 1130511270018580522) (lf 16175194349) (lf 16175194349)) (node (lf 918828887084204043) (lf 972859988789952534) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 614411) (lf 85766739034136) (lf 8781650069469870669862) (lf 614411)) (node (lf 7449468971) (lf 7114014772) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 9150666042126304673878) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 747680004065902600) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 8456306712) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184567) (lf 1117019159478976564) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008927826794610844) (lf 1103489670241091596) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211591) (lf 882809985133166600) (lf 3211591) (lf 3211591))) (node (node (lf 2214830093) (lf 819740900128636956) (lf 2214830093) (lf 2214830093)) (node (lf 46734412161093) (lf 1008922871206674490) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 138000520839200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 94566456131628) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 1117009263874179144) (lf 13758980293) (lf 13758980293)) (node (lf 2023651) (lf 134702926594110) (lf 2023651) (lf 2023651)) (node (lf 126450682724363) (lf 8191327228716233981974) (lf 126450682724363) (lf 126450682724363)))))) (node (node (node (node (node (lf 155653) (lf 136347495333899) (lf 882790193923620890) (lf 155653)) (node (lf 127005875364007) (lf 94562832302124) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 1117010363385823304) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 138002266783818) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1080949679992307736) (lf 7305793455477668479024) (lf 1155085)) (node (lf 11879702695) (lf 105559156588596) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 125352782102618) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 882787994900283400) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 1117004865827602456) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 131949851967540) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 1103500665357533196) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457353) (lf 972885277557686280) (lf 3457353) (lf 3457353))) (node (node (lf 120956816408716) (lf 85767947239452) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681079912863791333380) (lf 117654858416186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121016393) (lf 138001863180320) (lf 8121016393) (lf 8121016393)) (node (lf 3408255) (lf 7305604288900155785236) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204359) (lf 9060565050) (lf 108863999754272) (lf 1204359)) (node (lf 1400875) (lf 918828887084433452) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 126450951569480) (lf 16175079629) (lf 16175079629)) (node (lf 7986798679) (lf 1130522266879852612) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 116553870114840) (lf 253969) (lf 253969)) (node (lf 7583834161) (lf 131948912115764) (lf 7583834161) (lf 7583834161)) (node (lf 1777753) (lf 9150666049822886068324) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 91262015504392) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488019) (lf 125351037190168) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 1008906378532159542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315872) (lf 1130512368053829652) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408215) (lf 6493920523659648335884) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 85767947354140) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 1117018059967332410) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545428901930) (lf 1130507971080994852) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 112159246352408) (lf 6493992585651732906004) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 2483134469) (lf 1008923973335646294) (lf 7969786163542802956324) (lf 2483134469)) (node (lf 95668988559498) (lf 8412679162496524402732) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134467) (lf 963882478899740748) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 1130534363252768862) (lf 2056413) (lf 2056413))) (node (node (lf 1187857) (lf 112155286781976) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 117653784674356) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 134701985955848) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 999889283538255880) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 8456585240) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550622) (lf 1080963974583681078) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 1103490770423824406) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 738667307118886924) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 963856090620674076) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 1116998268757803072) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324271) (lf 1130511269750145062) (lf 69826438324271) (lf 69826438324271)) (node (lf 954848888546885643) (lf 7969876226739257507860) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 972878685722574886) (lf 1368199)) (node (lf 1062946280693907620) (lf 100061598367796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 117654858448982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 792714901499052040) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 105561572507672) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 123152416636980) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 1103464381473275916) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522871) (lf 101166881308680) (lf 3522871) (lf 3522871))) (node (node (lf 711654513434574986) (lf 85766739230748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 123151745351738) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 1103490770692259866) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 3557138469) (lf 864785690750517292) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385788735498) (lf 105561572851776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931)) (node (lf 3892740107) (lf 6494001593950499291158) (lf 3892740107) (lf 3892740107))))) (node (node (node (node (lf 155659) (lf 100064886734902) (lf 828753601236353050) (lf 155659)) (node (lf 1035927981531652230) (lf 1008900880973905964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 7114276936) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 1103489673596534846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 94561892663320) (lf 1071961177267748926) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 105560230330420) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 8456585306) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 999881586956746760) (lf 3244303) (lf 3244303))) (node (node (lf 116558702747794) (lf 1008922871206674456) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 100061598400566) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 1130485979774369812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293515) (lf 972886377069330440) (lf 3293515) (lf 3293515))) (node (node (lf 2214846491) (lf 1116978477548388380) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 7114276922) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584129097) (lf 134704670638112) (lf 7584129097) (lf 7584129097)) (node (lf 85770966892568) (lf 738671705165398036) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1335435) (lf 9060728890) (lf 909835981346619424) (lf 1335435)) (node (lf 58827831877675) (lf 1026915279751938092) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107962572) (lf 136347495776328) (lf 16107962572) (lf 16107962572)) (node (lf 16712130743) (lf 1130514570432561222) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 125351036878872) (lf 647215) (lf 647215)) (node (lf 132504104607919) (lf 1008918473160097844) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603545) (lf 134699569741832) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 108856349032456) (lf 3162395) (lf 3162395))) (node (node (lf 963857191810515078) (lf 1026943867054456856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956087) (lf 918834385582129206) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321433) (lf 1130488178931875862) (lf 15101321433) (lf 15101321433)) (node (lf 3277145) (lf 7305577262904345001996) (lf 3277145) (lf 3277145))) (node (node (lf 999903581552459926) (lf 85770363273244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768226848774) (lf 126452293746746) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177933) (lf 1130512369127571492) (lf 16175177933) (lf 16175177933)) (node (lf 123154362794008) (lf 6494001592850987663380) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 10000375941) (lf 1117010364392734806) (lf 7969885242734605287460) (lf 10000375941)) (node (lf 24741897609229) (lf 1026915279752085548) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 137455329968348) (lf 738667307118723080) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2214731785) (lf 123151745237016) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 117654858416180) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 138001460477960) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260715) (lf 855775192826560520) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 774704901707366428) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 954868679756480570) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 1130522263792844822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 882782497342226444) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 9150539929242110165056) (lf 5973286921) (lf 5973286921)) (node (lf 132507192058031) (lf 1130522264866586662) (lf 132507192058031) (lf 132507192058031)) (node (lf 1026906486007955484) (lf 7969903248337021779988) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4899086345) (lf 126452293746699) (lf 8191210143922015158310) (lf 4899086345)) (node (lf 1433647) (lf 105557411708980) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 891794094777597960) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 6040387608) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 137998104789004) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 972874282441244680) (lf 3309887) (lf 3309887))) (node (node (lf 86871821664394) (lf 1026906483658752028) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 131948912115770) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 1130525562596212762) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 6124994653782087483412) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565637) (lf 94564040212524) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624688778) (lf 1117004865827602504) (lf 13624688778) (lf 13624688778)) (node (lf 1666396739890462770) (lf 1103490772168654896) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 4832264203) (lf 8191102048734865047574) (lf 4832264203) (lf 4832264203))))) (node (node (node (node (lf 548899) (lf 117653516009483) (lf 972867685371379744) (lf 548899)) (node (lf 319525) (lf 1116987273641410604) (lf 319525) (lf 319525)) (node (lf 130305886822541) (lf 1035951066443415624) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 1103500668712976446) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 1026915279751708696) (lf 7305793463174249873470) (lf 112710479093893)) (node (lf 16040583343) (lf 112155286896692) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 1026943868799320160) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178773) (lf 765696601867108360) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 1117009263874179096) (lf 1237015) (lf 1237015)) (node (lf 483357) (lf 100064014319670) (lf 483357) (lf 483357)) (node (lf 15034212566) (lf 1130493676355878932) (lf 15034212566) (lf 15034212566)) (node (lf 3490125) (lf 999910174259494920) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 8412580074508629049372) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839618) (lf 1035951066443415610) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 827465) (lf 138004682096672) (lf 827465) (lf 827465)) (node (lf 9328558104) (lf 855765297221861396) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1597603) (lf 131950724382792) (lf 6494001601647080685604) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1116987273641525292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107962512) (lf 136347898544200) (lf 16107962512) (lf 16107962512)) (node (lf 2039929) (lf 1103512763877933126) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 136347495333912) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 112158642372660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 134700240912392) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 747687700647411720) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 1117015860944044056) (lf 18143619768341) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 1026920777310224438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 8781316788803793485836) (lf 3473755) (lf 3473755))) (node (node (lf 35736342700049) (lf 954848888949997596) (lf 35736342700049) (lf 35736342700049)) (node (lf 126457193447558) (lf 1117024657037197370) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 1130525563267301412) (lf 15906480301) (lf 15906480301)) (node (lf 131950455947288) (lf 8191102047635353419796) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 13221666949) (lf 9329000538) (lf 7010555472807673069606) (lf 13221666949)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 9150548947436481200212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640382) (lf 101164465094664) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187981) (lf 131948912001048) (lf 1187981) (lf 1187981)) (node (lf 105015777091763) (lf 123151745499188) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509781) (lf 138001997414408) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211569) (lf 972868784883023880) (lf 3211569) (lf 3211569))) (node (node (lf 50031738724379) (lf 7895981168451274506268) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 105560230330426) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 1130493676758532122) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457387) (lf 7453223273088327909388) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 1008892086894460956) (lf 11476983971) (lf 11476983971)) (node (lf 58829174317131) (lf 8412724209487914467392) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902830) (lf 1130500274902138922) (lf 16040902830) (lf 16040902830)) (node (lf 94567328546860) (lf 792716001010778134) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 106507) (lf 85765396856856) (lf 8781541983078813581350) (lf 106507)) (node (lf 7449485359) (lf 123151745237044) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 1035945569153761366) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 693636807732150280) (lf 3178761) (lf 3178761))) (node (node (lf 29138736029715) (lf 7114129432) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 125352782102580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 111063023042568) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 1116978477548339228) (lf 2214830107) (lf 2214830107)) (node (lf 14161633475) (lf 1026932871938015290) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 137999849668640) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 7453160227091591118868) (lf 3473785) (lf 3473785))) (node (node (lf 125355399856260) (lf 94565113954348) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524098199564) (lf 1035944469373550664) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007251) (lf 1130522265537675312) (lf 2007251) (lf 2007251)) (node (lf 6040223755) (lf 999900282413105174) (lf 6040223755) (lf 6040223755))))) (node (node (node (node (lf 1204357) (lf 125351036928011) (lf 972868784883023904) (lf 1204357)) (node (lf 3288637449) (lf 8412580083304722071596) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 125351439925320) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1103490773510832196) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 3892740120) (lf 8191327254005001420868) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 123151745351732) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061571222) (lf 1117015861346893920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 909811792090447880) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 117654858416152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434221) (lf 864791191127326774) (lf 434221) (lf 434221)) (node (lf 14967029918) (lf 138001058529300) (lf 14967029918) (lf 14967029918)) (node (lf 3473749) (lf 666609712812425228) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 123153758814266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991305) (lf 1130496975964553252) (lf 991305) (lf 991305)) (node (lf 9328607256) (lf 972858889278324756) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 1409359877) (lf 1008922873824018516) (lf 7305676355290286866468) (lf 1409359877)) (node (lf 783720904639398026) (lf 8412670155297269645356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 963882476483821644) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 1130534361910591562) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302663) (lf 100061598367768) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 1035944469373550644) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769429) (lf 134701180551176) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293473) (lf 882795691481792520) (lf 3293473) (lf 3293473))) (node (node (lf 48930482233367) (lf 125352782102552) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372719) (lf 8855464076158700388406) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 138001058545686) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 7010456379322219577356) (lf 3342687) (lf 3342687))) (node (node (lf 87046201075363972919820312) (lf 9150539909450900865052) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4899528773) (lf 105559156654144) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574827) (lf 1130500274633703462) (lf 69826572574827) (lf 69826572574827)) (node (lf 85765396856843) (lf 891813891221798932) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 855785095410728998) (lf 188423)) (node (lf 130304007577765) (lf 1035922480751755308) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237781) (lf 9150593983432754987092) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 693635708220506120) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1035933474257109016) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 136347495645236) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570708) (lf 138003608223752) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506485) (lf 882798990016725000) (lf 3506485) (lf 3506485))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953518256) (lf 112155286896698) (lf 12953518256) (lf 12953518256)) (node (lf 7449927719) (lf 138001058578458) (lf 7449927719) (lf 7449927719)) (node (lf 3244399) (lf 7305658327697637818380) (lf 3244399) (lf 3244399))) (node (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1008911878103760960) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 1130512369530224682) (lf 16175194289) (lf 16175194289)) (node (lf 94567328858156) (lf 6125057705276382412822) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1155211) (lf 963856087935844376) (lf 7305703380186586021930) (lf 1155211)) (node (lf 4228243495) (lf 131948912001076) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1117010363788755030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 765694402843820040) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 954875276826345496) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417590) (lf 131948912394292) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1130511268005314572) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 891817184522125320) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 819740901202378780) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 116555346772026) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040457) (lf 16443179040) (lf 6913040457) (lf 6913040457)) (node (lf 3219847) (lf 6125012668180596998164) (lf 3219847) (lf 3219847))) (node (node (lf 6912663591) (lf 819749694074175532) (lf 6912663591) (lf 6912663591)) (node (lf 14832738507) (lf 117653784674376) (lf 14832738507) (lf 14832738507)) (node (lf 2023635) (lf 138001461477438) (lf 2023635) (lf 2023635)) (node (lf 9060565044) (lf 738675003700281370) (lf 9060565044) (lf 9060565044)))))) (node (node (node (node (node (lf 286725) (lf 136348770959412) (lf 891797393312579610) (lf 286725)) (node (lf 819750800901554310) (lf 918828887084318764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 117656200593480) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 138003206307928) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 1116978477548142616) (lf 7969876242132420296752) (lf 42334217805837)) (node (lf 12819243183) (lf 1008911876090232884) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881991) (lf 126450951569498) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 891795194289242120) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670533) (lf 112158642372632) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341803) (lf 136347898544180) (lf 4228341803) (lf 4228341803)) (node (lf 52232909938767) (lf 1130525561656688652) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162443) (lf 999906875724562440) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 1008892084880883740) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 117656200593466) (lf 117111747289283) (lf 117111747289283)) (node (lf 991335) (lf 138001997414432) (lf 991335) (lf 991335)) (node (lf 3441023) (lf 7969687075554907602964) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335431) (lf 7114014731) (lf 118759604551712) (lf 1335431)) (node (lf 25841543503907) (lf 954857684640268332) (lf 25841543503907) (lf 25841543503907)) (node (lf 15101173905) (lf 1080990361923141704) (lf 15101173905) (lf 15101173905)) (node (lf 7986667575) (lf 1130525565414785092) (lf 7986667575) (lf 7986667575))) (node (node (lf 385041) (lf 117653515960344) (lf 385041) (lf 385041)) (node (lf 7583703057) (lf 136347495497780) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 96760244731912) (lf 3408153) (lf 3408153))) (node (node (lf 118209782145171) (lf 7114276888) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244527) (lf 1080963973643829302) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315872) (lf 1130514567077117972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 828743704692031500) (lf 3424599) (lf 3424599))) (node (node (lf 12819095703) (lf 1008892084880998428) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 126450951569466) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 1103489671851704356) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 116557292929048) (lf 7231862348601457147924) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 4630618117) (lf 1035945571099918422) (lf 882806693040783396) (lf 4630618117)) (node (lf 1417261) (lf 8486466138791496826924) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1008918473160212556) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 666609712007053320) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 116553870163992) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1008923970718318644) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 138000520839176) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 1071946878649925640) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233353) (lf 1117024657037197336) (lf 48930482233353) (lf 48930482233353)) (node (lf 105565935485086) (lf 1116992771602710582) (lf 105565935485086) (lf 105565935485086)) (node (lf 1603336999258325028) (lf 1130512368188047382) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 747674506507845644) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 85769021243420) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 105561572573248) (lf 5973286981) (lf 5973286981)) (node (lf 110620845065368920025317422) (lf 1103490771497566246) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85770967400476) (lf 7453376399873705295892) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 1630343) (lf 123154631475296) (lf 999900283486847014) (lf 1630343)) (node (lf 1062946280693907596) (lf 1026920777309929524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 1117010363385856086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 101165002031112) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 112155286896664) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1080987063388209204) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1130485979237498892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 855780690384781320) (lf 3211583) (lf 3211583))) (node (node (lf 711654513434574986) (lf 963856087936040988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 125351037042746) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 1130512368456482842) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391859) (lf 7305793435686459179020) (lf 3391859) (lf 3391859))) (node (node (lf 6778363941) (lf 94562832252972) (lf 6778363941) (lf 6778363941)) (node (lf 112163810721930) (lf 1116998269160849472) (lf 112163810721930) (lf 112163810721930)) (node (lf 811091) (lf 138001058758704) (lf 811091) (lf 811091)) (node (lf 9328607284) (lf 828753600967917590) (lf 9328607284) (lf 9328607284))))) (node (node (node (node (lf 548875) (lf 105557411708939) (lf 7305793443383040573466) (lf 548875)) (node (lf 8486322024707295297670) (lf 1026915279751823404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738445) (lf 136347495645256) (lf 14832738445) (lf 14832738445)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 94562832187416) (lf 972886383511928902) (lf 95118293082253)) (node (lf 16040452267) (lf 1080969471201902644) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 131949851967578) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 1071939182068416520) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 1026937269984591896) (lf 116558232961156) (lf 116558232961156)) (node (lf 532539) (lf 1008906378532044854) (lf 532539) (lf 532539)) (node (lf 105785658228184424664121374) (lf 1130488178797658132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391821) (lf 999907975236206600) (lf 3391821) (lf 3391821))) (node (node (lf 2214846487) (lf 85770363158556) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 136347495645242) (lf 117111747289221) (lf 117111747289221)) (node (lf 925797) (lf 138003205521440) (lf 925797) (lf 925797)) (node (lf 85763786211339) (lf 747678904554356756) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1597579) (lf 9329164346) (lf 999907975236206624) (lf 1597579)) (node (lf 32438747488291) (lf 1035922479140896812) (lf 32438747488291) (lf 32438747488291)) (node (lf 15034056848) (lf 8456585288) (lf 15034056848) (lf 15034056848)) (node (lf 16577781975) (lf 1103500669249847366) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 126450682724376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 1026932871938015284) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 137998104625160) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 111055640723464) (lf 3195163) (lf 3195163))) (node (node (lf 963870385950048390) (lf 1035951066443415576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823350956079) (lf 8265060179407863906358) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305049) (lf 137998775877654) (lf 15101305049) (lf 15101305049)) (node (lf 3359067) (lf 7453151215494289850380) (lf 3359067) (lf 3359067))) (node (node (lf 35736342732825) (lf 9150503880653881835548) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 131948912394298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 1103492970386636836) (lf 16175177901) (lf 16175177901)) (node (lf 125353386082328) (lf 828753600833699860) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 11074117765) (lf 123154631229530) (lf 8191327236412815376420) (lf 11074117765)) (node (lf 26941055082509) (lf 1035922479141044268) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 1117004866230616140) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826975096895) (lf 747674506507681800) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288473609) (lf 125351036928024) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1080981565829988404) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 134703328296968) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309867) (lf 882796790993436680) (lf 3309867) (lf 3309867))) (node (node (lf 50029859676187) (lf 7084324429206577840156) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592305) (lf 105559156588602) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260036) (lf 1130525562327777302) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178857) (lf 891789696731185164) (lf 3178857) (lf 3178857))) (node (node (lf 11476967587) (lf 8486511165991677591580) (lf 11476967587) (lf 11476967587)) (node (lf 12101460469257547055112) (lf 105560230543424) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16108085478) (lf 1130525563401519142) (lf 16108085478) (lf 16108085478)) (node (lf 85769020735495) (lf 8191264177221939052564) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 4899151881) (lf 136348770959466) (lf 7305793449980110340134) (lf 4899151881)) (node (lf 3288719403) (lf 4832313396) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 9150593984532266614870) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 909808493555515400) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 123151745351704) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 125351439925300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 999895880608120840) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1035913683047710748) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 136347495497786) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 6493929535256949604372) (lf 3408249) (lf 3408249))) (node (node (lf 94569074278532) (lf 1008900880973856812) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 963886874261880904) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1130512369932877872) (lf 2023669) (lf 2023669)) (node (lf 112155286732811) (lf 8781397859094644441110) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060433978) (lf 792724797103849504) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 94566456180780) (lf 3288653833) (lf 3288653833)) (node (lf 8707854107422429315212) (lf 1117015860944044104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 1130522266477199422) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552835717) (lf 1080958476085461016) (lf 7453376426261984362564) (lf 112711552835717)) (node (lf 1450033) (lf 116553870278708) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 101165404733448) (lf 3195157) (lf 3195157))) (node (node (lf 30238650343447) (lf 117653784674328) (lf 30238650343447) (lf 30238650343447)) (node (lf 532533) (lf 864791188845625398) (lf 532533) (lf 532533)) (node (lf 123160269340830) (lf 1130494775867523092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375445) (lf 999917870841004040) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 123152416636986) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121098313) (lf 1103473179177041956) (lf 8121098313) (lf 8121098313)) (node (lf 100064618266648) (lf 882786895388737556) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938015243) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 94566456295468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 954875277229064268) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 1130534361642156102) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 8456142872) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 116554273030196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106505241) (lf 137998775795720) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211553) (lf 765702099425329160) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 123153758814232) (lf 13745439023113) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 100062672404534) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3490139) (lf 6051225687487578062860) (lf 3490139) (lf 3490139))) (node (node (lf 53330676293657) (lf 8412670146501176623132) (lf 53330676293657) (lf 53330676293657)) (node (lf 126458200121478) (lf 131949851967546) (lf 126458200121478) (lf 126458200121478)) (node (lf 1080994217999302828) (lf 1103512761596231716) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 136348502523928) (lf 7305676346494193844244) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13221798021) (lf 136348770959450) (lf 7305703377987562766374) (lf 13221798021)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1026937269984641108) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563509310) (lf 891789696731021320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1450129) (lf 136347495383064) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 125351037190196) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 138002265882632) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309873) (lf 999890383049900040) (lf 3309873) (lf 3309873))) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 1080969471201902650) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820014244) (lf 1130494776270176282) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506539) (lf 7969732107153134878732) (lf 3506539) (lf 3506539))) (node (node (lf 12013854883) (lf 1035913683316555804) (lf 12013854883) (lf 12013854883)) (node (lf 50032947060803) (lf 8486511185782886891584) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974385) (lf 138001058709546) (lf 1974385) (lf 1974385)) (node (lf 94561892663307) (lf 101165136347158) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 221195) (lf 819740897712504856) (lf 8191327237512327004198) (lf 221195)) (node (lf 3154468903) (lf 125351036928052) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 1035945570495938646) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 82465519747080) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 131948912115736) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 126450951569460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 138001058463756) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 118759604551688) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 85770363109404) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 112157300195386) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 134701583253536) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506553) (lf 7969669061156398088212) (lf 3506553) (lf 3506553))) (node (node (lf 1026915284114751620) (lf 1080958476085526572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 116555346772040) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 1130525564072607792) (lf 2007219) (lf 2007219)) (node (lf 125351036878859) (lf 7305793441184017317910) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 1335429) (lf 126452897726522) (lf 1071947978161569824) (lf 1335429)) (node (lf 401445) (lf 864785693569187884) (lf 401445) (lf 401445)) (node (lf 6375989319) (lf 1080989262411497544) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1130512371275055172) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 105557411659800) (lf 8191327255104513048646) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 125351037042740) (lf 3288702993) (lf 3288702993)) (node (lf 9076770979996205891734) (lf 8855473108646722584676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 972862187813158920) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546404981246148614) (lf 1117010363385823256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 434205) (lf 9150449851752004452406) (lf 434205) (lf 434205)) (node (lf 1843297) (lf 1130507970007253012) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 6051198665889813790732) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 864776898818342940) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839556) (lf 1035953265466703930) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13282196226605658701896) (lf 1130500274499485732) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 105562176487448) (lf 999880487445200916) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 7969759141945038684196) (lf 2483101701)) (node (lf 783720904639398026) (lf 8855392013067104190508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 8412679180088710447180) (lf 14430150867) (lf 14430150867)) (node (lf 1121531563521802424) (lf 1130525566756962392) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 1008906378532012056) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 116555346772020) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287332377) (lf 137999715434504) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211559) (lf 891802890870751240) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 126450951569432) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691372703) (lf 8855473083357955145782) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 7231817308207136849932) (lf 3375457) (lf 3375457))) (node (node (lf 87046201075363972919820304) (lf 963856088204754972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 1008911876090298432) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 134702523793446) (lf 69826572574823) (lf 69826572574823)) (node (lf 85771235524636) (lf 972878684514615316) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 882806693175001126) (lf 319495)) (node (lf 130304007577741) (lf 100059450884148) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 9150611997831264501844) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 81366008102920) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 105560230330392) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 8456454196) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687700) (lf 138004682096648) (lf 123159866687700) (lf 123159866687700)) (node (lf 3522869) (lf 891806189405683720) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897477251082) (lf 819740897712701468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 116553870278714) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1130507970409906202) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 7305676342096147333132) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 1116978477951549468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 8486529200181396406336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177905) (lf 1130514568553513002) (lf 16175177905) (lf 16175177905)) (node (lf 1026915279751708683) (lf 6493992586751244533782) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1269899) (lf 85767946993688) (lf 7969786166841337839658) (lf 1269899)) (node (lf 7449468967) (lf 136347495383092) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1026943867054456922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 792716001010696200) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 963882476215304216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 136347495776308) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 999903577189629960) (lf 3260743) (lf 3260743))) (node (node (lf 121506572181645) (lf 864776894657544220) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 1117009263874179130) (lf 55531042054213) (lf 55531042054213)) (node (lf 843877) (lf 16845832224) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 828747003763834900) (lf 3416479) (lf 3416479))) (node (node (lf 30239724199971) (lf 8412535047308448284716) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906480331) (lf 1008923970718318664) (lf 15906480331) (lf 15906480331)) (node (lf 2023603) (lf 134703329247300) (lf 2023603) (lf 2023603)) (node (lf 7113965579) (lf 747682203089240090) (lf 7113965579) (lf 7113965579)))))) (node (node (node (node (node (lf 548869) (lf 8456142859) (lf 972862187813208090) (lf 548869)) (node (lf 1035923583015338118) (lf 954857684640153644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738501) (lf 123151745499208) (lf 14832738501) (lf 14832738501)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 85770362912792) (lf 7969885249331675054128) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1026926274868150324) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881943) (lf 1080990361923141722) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 909809593067159560) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 963886874261880856) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341787) (lf 864791188308705334) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451415) (lf 1130534357749841932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195211) (lf 1071964470836232200) (lf 3195211) (lf 3195211))) (node (node (lf 120956816359564) (lf 85769020981276) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840311491) (lf 125351037190202) (lf 125907840311491) (lf 125907840311491)) (node (lf 843849) (lf 134703730999328) (lf 843849) (lf 843849)) (node (lf 3506559) (lf 8191048004439824875540) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597575) (lf 9329000506) (lf 1071961172301299744) (lf 1597575)) (node (lf 32438747504683) (lf 94564040376364) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 1117019159478976584) (lf 16174915729) (lf 16174915729)) (node (lf 16712130791) (lf 1103512763743715396) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 6040223768) (lf 647179) (lf 647179)) (node (lf 91882494649641645491191824) (lf 8456306740) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603593) (lf 1080990362862747750) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 12348293128) (lf 3424537) (lf 3424537))) (node (node (lf 118209782210711) (lf 136347495645208) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956091) (lf 100064014434358) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556769312) (lf 1130525562193559572) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178841) (lf 7010429357724455305228) (lf 3178841) (lf 3178841))) (node (node (lf 14966579351) (lf 1035913683047874588) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 1080990361923141690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164155175485482) (lf 1130511269615927332) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 117656804573208) (lf 7969732111551181389844) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 4630683653) (lf 1035945568885194763) (lf 7969876235535350530084) (lf 4630683653)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 963886882651390098) (lf 112158642487372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007261) (lf 693631310173929480) (lf 2007261) (lf 2007261))) (node (node (lf 2214731789) (lf 117653516009496) (lf 2214731789) (lf 2214731789)) (node (lf 100067571941522) (lf 1026938369496236084) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287234073) (lf 16443179016) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195179) (lf 792724797103849480) (lf 3195179) (lf 3195179))) (node (node (lf 10330573011789929414664) (lf 136347898544152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144030826654) (lf 105557948629050) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130307497681093) (lf 1130514567211335702) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391845) (lf 101164465258508) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 1116978477548650524) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 9150503900445091135552) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332567638062) (lf 1130512369261789222) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 85767946993675) (lf 7969885233938512265236) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 4899020805) (lf 1117019160485757030) (lf 1071957877524906022) (lf 4899020805)) (node (lf 1062944631225090188) (lf 100062672109620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 117656200626262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 855765297221763080) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 116553870278680) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1117015860944044084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 1130488178260787212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 882802288551657480) (lf 3244351) (lf 3244351))) (node (node (lf 86871888846986) (lf 85767947190300) (lf 86871888846986) (lf 86871888846986)) (node (lf 13624713411) (lf 126450682888250) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 1130514567479771162) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506547) (lf 5682272796012252938260) (lf 3506547) (lf 3506547))) (node (node (lf 6778429477) (lf 954857684640104492) (lf 6778429477) (lf 6778429477)) (node (lf 13691871370) (lf 1035940071326974024) (lf 13691871370) (lf 13691871370)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059)) (node (lf 105557411659787) (lf 7305658333195195957270) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 286739) (lf 9060286522) (lf 8191327230915257237530) (lf 286739)) (node (lf 3288653861) (lf 1035922479140782124) (lf 3288653861) (lf 3288653861)) (node (lf 15906480269) (lf 8456454216) (lf 15906480269) (lf 15906480269)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269))) (node (node (lf 112711552868493) (lf 954857684640038936) (lf 1071965575314260038) (lf 112711552868493)) (node (lf 12819226791) (lf 1116998268757737524) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 136347898544218) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 84664543035400) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 1035944469373550616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483381) (lf 100062672142390) (lf 483381) (lf 483381)) (node (lf 105785658223678075989245982) (lf 137998641659924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440973) (lf 1071965570347876360) (lf 3440973) (lf 3440973))) (node (node (lf 4228128799) (lf 864776895194464284) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 8456454202) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121000009) (lf 138003608223776) (lf 8121000009) (lf 8121000009)) (node (lf 85771235328024) (lf 792714901499150356) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1335443) (lf 117656804573256) (lf 999910174259494944) (lf 1335443)) (node (lf 58827831894059) (lf 94565114118188) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107798672) (lf 1117024657037197384) (lf 16107798672) (lf 16107798672)) (node (lf 16577781943) (lf 1130522267014070342) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 7113965592) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 112157300195380) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 134700106678280) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 118753161641992) (lf 3244315) (lf 3244315))) (node (node (lf 963870386419851398) (lf 123152416636952) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823216705591) (lf 8412634131997808754742) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095064) (lf 1103472078725873686) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391835) (lf 7969660049559096819724) (lf 3391835) (lf 3391835))) (node (node (lf 53328528777241) (lf 918820094346887196) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 136347495776314) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 1130514568150859812) (lf 15906676941) (lf 15906676941)) (node (lf 126452897726488) (lf 7305658332095684329492) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 13221601413) (lf 126452897726554) (lf 828755801064947750) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 94565114265644) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 8265105231896812109908) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 765688905285599240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 126450682773528) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1117010363385823284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103972048137830297584173080) (lf 138001863180296) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3326251) (lf 891803990382395400) (lf 3326251) (lf 3326251))) (node (node (lf 32437539397651) (lf 774704902646890524) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592289) (lf 1008911876090232890) (lf 4362592289) (lf 4362592289)) (node (lf 1099008066820260004) (lf 1130534358420930582) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391851) (lf 972854491231813644) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 8855446047466539712540) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1116998268757950528) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 1103512761730449446) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116978478823964700) (lf 8191327227616722354196) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 79791760533807327459983364) (lf 8456585227) (lf 7969885243834116915238) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 116553870164020) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 8855464093750886432854) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 972858889278226440) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 125351037042712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080989262411497524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 107764488110088) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 85769020932124) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 8456306746) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 134701180551200) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 828744804740546580) (lf 3424633) (lf 3424633))) (node (node (lf 125355869642914) (lf 1026915279751774252) (lf 125355869642914) (lf 125355869642914)) (node (lf 42336231399437) (lf 1008922871206674504) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130514568956166192) (lf 2056437) (lf 2056437)) (node (lf 116553870114827) (lf 7969786155846221561878) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 1106053) (lf 6040272907) (lf 101166210138144) (lf 1106053)) (node (lf 401447) (lf 864785691287486508) (lf 401447) (lf 401447)) (node (lf 5302214727) (lf 123153758814280) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 1116987273641295896) (lf 7969885260326791331908) (lf 112711552966797)) (node (lf 3288719405) (lf 117653516124212) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061571270) (lf 1080987063388291168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 855768595756695560) (lf 3227925) (lf 3227925))) (node (node (lf 47832447000599) (lf 1008923970718318616) (lf 47832447000599) (lf 47832447000599)) (node (lf 532525) (lf 7822284278442500816950) (lf 532525) (lf 532525)) (node (lf 15034212510) (lf 1130496974890811412) (lf 15034212510) (lf 15034212510)) (node (lf 3391829) (lf 5534689831825006821388) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 864776897476165660) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 1080987063388209210) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 991345) (lf 1130494776941264932) (lf 991345) (lf 991345)) (node (lf 9060171800) (lf 891794094777696276) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 1089541) (lf 1080976068271767563) (lf 7305658340891777351716) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8412634126500250615852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 1130522267282505802) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 100059450884120) (lf 1302667) (lf 1302667)) (node (lf 1080961229026328720) (lf 1008922871206674484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 137999044263944) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244321) (lf 792723697592205320) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346069) (lf 1035953265466703896) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 100064014581814) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 1130500273559961622) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 6125012663782550487052) (lf 3277151) (lf 3277151))) (node (node (lf 87045020344130017658339344) (lf 8486457122796149047324) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035945575395639430) (lf 136347898544186) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999)) (node (lf 136348770959384) (lf 7969786154746709934100) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 1105927) (lf 9060728922) (lf 7969786164642314584102) (lf 1105927)) (node (lf 130303739125925) (lf 1026915281496997932) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 1080980466318393428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 972854491231649800) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 8456192024) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 7114276916) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 134704670638088) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391797) (lf 1071947978161569800) (lf 3391797) (lf 3391797))) (node (node (lf 50031738707987) (lf 8412490002516081475612) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953567416) (lf 1116998268757737530) (lf 12953567416) (lf 12953567416)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455)) (node (lf 3539307) (lf 6494001588452941152268) (lf 3539307) (lf 3539307))) (node (node (lf 15235080355) (lf 1116978477548781596) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 8855446067257749012544) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210993) (lf 1130507971483648042) (lf 7584210993) (lf 7584210993)) (node (lf 94567328596012) (lf 882787994900365334) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 352267) (lf 85765799510040) (lf 8781623047872106397734) (lf 352267)) (node (lf 4228243499) (lf 126450682773556) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 117656200757334) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227913) (lf 738672804676943880) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 136347495497752) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 1080990361923141684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 1130507969470382092) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 122058139484168) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 7822239228152575868956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1080976068271767610) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 138000118136864) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539321) (lf 8191029990041315360788) (lf 3539321) (lf 3539321))) (node (node (lf 125355869642884) (lf 1116987273641361452) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098150412) (lf 1080980466318344264) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056439) (lf 1130534360165761072) (lf 2056439) (lf 2056439)) (node (lf 126452897726516) (lf 8191246163922941165590) (lf 126452897726516) (lf 126452897726516))))) (node (node (node (node (lf 1597573) (lf 126450682773515) (lf 104465953177632) (lf 1597573)) (node (lf 303113) (lf 9150449846254446313516) (lf 303113) (lf 303113)) (node (lf 7449731143) (lf 1117018059967332424) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 1103492972534120516) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980976582794) (lf 4832264216) (lf 8781650087062056714310) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 126450682888244) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061472918) (lf 9150621013826612281444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 999883785980035080) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279848181766) (lf 117656200593432) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 368669) (lf 864791192469504054) (lf 368669) (lf 368669)) (node (lf 53332690018337) (lf 1103489670777962516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 6124985642184786214924) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 954848888547246108) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 125351439925306) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 134702523777060) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060286488) (lf 1071938082556870676) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 4630585349) (lf 117656804606038) (lf 828759099465662500) (lf 4630585349)) (node (lf 95669055742090) (lf 9150539918246993887276) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 8486466156383682871372) (lf 14295916739) (lf 14295916739)) (node (lf 136905573990584) (lf 1103512765085892696) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433759) (lf 105557411708952) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 1080980466318344244) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 137999849668616) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227943) (lf 909817289648668680) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 126452293746712) (lf 18143619751945) (lf 18143619751945)) (node (lf 864796144030826654) (lf 1035927978309894198) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 1103489670912180246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408225) (lf 7305604284502109274124) (lf 3408225) (lf 3408225))) (node (node (lf 87046201075363972919787536) (lf 8486466129995403804700) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286983) (lf 1026926274868215872) (lf 5973286983) (lf 5973286983)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327)) (node (lf 85765799510027) (lf 7305766418486741418004) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 581639) (lf 1080987064931844192) (lf 891813892429758502) (lf 581639)) (node (lf 130303739076749) (lf 100060390408244) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1026938369496268886) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 738671705165299720) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1080969471201902616) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1026943867054456884) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221012) (lf 1103463281961631756) (lf 136354006221012) (lf 136354006221012)) (node (lf 3359031) (lf 909820588183601160) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 85765799706652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 117653516124218) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1103489671180615706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 7969759128750899150860) (lf 3309935) (lf 3309935))) (node (node (lf 1351717) (lf 819749693805723692) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8855464081656258527296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124990128) (lf 1130522265135022122) (lf 132507124990128) (lf 132507124990128)) (node (lf 1080958476085461003) (lf 7231862349700968775702) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1400971) (lf 1026906483658555416) (lf 882806693846089776) (lf 1400971)) (node (lf 7449600047) (lf 105557948629044) (lf 7449600047) (lf 7449600047)) (node (lf 122610110882003) (lf 1035951066443415642) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 101165136265224) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 112156226453528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 8456585268) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034767) (lf 1130512367516958732) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 891820483057057800) (lf 3342663) (lf 3342663))) (node (node (lf 86321998758028) (lf 85766739279900) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 117653784674362) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145481) (lf 138001460477984) (lf 7584145481) (lf 7584145481)) (node (lf 3359103) (lf 7010456383720266088468) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120685952352403462) (lf 819749698637578284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 1026938369496236104) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 134703463465030) (lf 2056419) (lf 2056419)) (node (lf 9329000500) (lf 101165404782618) (lf 9329000500) (lf 9329000500)))))))
set_option maxRecDepth 524288 in
private def p35708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266ce8d531ae236cc6d780dd019e00228b0c28f06920b646d0915f9bca086c66451098c820a3c8ae82631c120d2416c82eb1a753826017912b006606a40d283eb1a6e34c46958d471a9a091c2cf84e5149d0d0e1a18d348c7302cc31c4da79b4e32f41de8daa868735dc6e98d571bc23774067827300ea0374004c42109ca0022117c641068608bc03d910922a20a3c704826322bb074c1214e09a2a2455c704515b838e01dc20583ff1c5238ec0248361002945661a581b6a2af0d4c8aac2d9068145468848db71ba2084466e513b86a644ce88c80c0a22f0d2c1658340a21308bc1a182591bee445c031828f03964424102512983260462384c2151bed08be11780b7226508be6838343229e364c063828500e6190c8a88de30e1244cc05d81a9034a06847218d4f1ada060c0b8822f02723372117c0dd00b6447c894913b015a09d46e882050596046434c869b0cb2197435986ad0372056c0ac8501045e2762899c343229e0a1489947098686453c1428709226744cc1a247099a0e0d0c6c9802f225635b40b891511bc6190413381cb1ba209d402e8033018e44a403981a9034a0fac7218d4f1c76447c06e84e50e11454e3bd86aca2a3341c1a1914f1b26031c894828500e6091412882431b6e00bc0198043225635b40b880870cf619643559151068a06a40d283eb1c86353c71d80dd09ca056a8a8c3432266453e320914d84ca09a403f828b2291452e1349149839a090a8a3c7790ded1c260ad80ad0cc71ab43bd86888013056c35686b10cba198c3448709015a00241ee4343868638228a2c6b10eba1c228a1c6b3037144ee06e805b2275450603e8166a247448c0b8807b1a0d44fe1a0913986920a141ad51198c0617dc030806305e6446a1a1d119068637dc1a98345226f02cc1594343a25a378c1a182471b6e0924683804d00f644646c98cdd227205b404c9137146544e602c80cf225209b403b9139035206940d08e431a9e35b488f8139227b0374056913b8d0e1a2434586590cba198435986ad0d3a06e40ad84fd023544e61a4913785b244d610a8dd0a2570684888512581be04a288bd1171ba1292634f875d0d81290634c87790ce51f6e35a87838ef61a521a1c7db1c120d4c6fb8783068607bc6db820f1ba2290416c83488fb71e0c52083448f071f6c3c18a4894830d0c14782851ba237dc10781ef1b6d1f6e3ed912b0c0217dc05981a9034a06847218d4f1ada03748928e3b21a238d425084751481292630085f7035206940d08e431a9e35b42728e3b21a2292471a513386a63822524c4a108ea2922896c07f225944c61ff83e68f07190c30085f7016602dc0d481a50342390c6b68d930a0e13948918e3b21a20f9c250895307fe060a3a7c7830efa1d3a897c2db025144b6145823ea25744a46c941ef83de00740fb51298312062c0c68d6d1a9e445603e912886870d0c88d9114a253039c0b551278ef21a1a892cd6d1b26448c88f80750c8613944aa815b03060604358804b013a198c1f6870907ba0d842058e28a24705b40b781711a52341c890c04b0131447e20e8419223b38d48688e3aa23702ec05e8348a22b445488cc28f050a37446fb9117842a337288ac3430682337470483531bee085410d8dd1146b289c6db4a33816602d41a44a2f80c628a61478a27839608121a1ccdd068617dc2f7863b05b208646e84a2388ba0432338c063051e072c103463986b60d121a1c343094619042ff85ef0642153451986390b2e28c48588a27146a28bc71d861507ae194c511877f084619c4514873d0a02148231cccdd0bfe17dc1e18e350c7242ca519c5ff0bee28cc2c38a590c7344242b843438bee17bc72083430c7228cc1e58cdca227007c885c03303d90d0e1a1910aa22301f40b5510ba212390432086010bfe17dc2f78d4f0a9a15c4885910fa1661272885d10b08de390c886c1a90a35442e2c28a44a2130b64704434385b638221a0c343017e0d02883c2930ba519be33786e283af184426a863c83ab07540eb860aa20b113c38e86350cdb19b43ba50ffa1fe1dfa881c1af0a45440630a86548daf1df436b50ff8ce21dac31a50fd8c460e9423d50fb8c56183417c863ca1f3183431c50f78c2a18d287ac1d1006943ce38c844e85470a8c52950f18c42195236fc7810dbd43be29087170efa1cfa876c439089d43ae08b82d08e331dc438c50e980da12d4744472d8e2a1b863c0872c8cd719ac37082d0a1cf11ec38a87218f021c82872c35921c70ac415580c0a1c31894258811708f9437e2ff85f1215908ee145823a8edf14843b787710e814376307854d0c92118286dc4a721b310dc22650d7803600c41ca50d581c6041a869c36d07c94346040836d07d52ece06f8106974f2ecc2c28ba6a19f041c01781f2a19b01941d9862d0761432e37e90c98eba1a7a0e8c1cf03a2182a863c0650765431603283b0a18702041f550c18c52144a85fc0e5088d42f62d9864a8c7f183431f43e581020f9224fc5f709362e0a24cc49f0bf6126285dc5290c9542e621990b78166145a85accd509ca336a858c08106ce42c2859c06506ca0eca858c3f907c942be30085f3215b13dc32550ab851a08fa3a3c77d0e8d42a6277864aa14f194c3b590a58f021dfa0b2c0ed02c9428e21f8441006908360e982890419428627e843b09cd) (ReplayFast.packedGroup 6 0x2c3a8fac61f0a0619528f9ce11083638628f7c07d23dd47c60d08348a3df090411f802f017e44428f6c19f222947a603e91e8a3d701f401c803b19ee34748f4c0e102f605a28f3c139026a343a3c0c40b01391dfe3c0877f22011a5634a877b0ce947866ab859f1acd476e85a8cb6a2e746c48b9516584da09bc6dc510980b637846ed9109033645928d8c21723620b641108cbea363085c14a87cd23c20a4c8f191a5225a45a488d834106920d2c0d485d10baa476c6998db92362373402d826d1c1246d620e84192369476e102801d23b547962838d4ca3c7069416d8348a3c30a543e68293034244ac1a4802f00360b6465f81ed23bf086c6cb51dd81c244aa8edc21d044232fc65e91d9839607b28ebc30f1295448605980b7224147568ea91d719c205bc67351d782ee05c468651d59a1e35440ba8ceaa25f01840d2912ea3a736240c68d46a34b4694695818b1a5947060c48d77031606346ab91151a6946fe14a865ca347046406e80d91a191b163bc86c494b747048d18cf08ccf146c28b86618a56127232ec22f0f9a085432e841b083e45fa32ec22f0f9a46fc10a80cf00ba09cc00491d3198201dc05686890d1e197433386c70e0e1d7c8eb8661049232b403d91d48cc30174117827300ee02b434586610d7e1a2432e86c7039217fc2fb82330b3e33548bf90d10abe15e452d81ff0b760b2c704834b068147568e1807704e601348ea829f226233542cf85c50aae157c669806501a602741d983ed06ba0f7a8eac1c900ee47528ebc1c900ee09cc122914f23ab08cc2cf913119a9474e03f828b047e453c12a91c2a3a337748688ddaa37f46fc3e651cf87ce46a41f691cd807202228e5c1c90abe07fa8e4c7690d7d471e09a8118a38b03340648caca387083c10a8cbca38309341248d9a8cb3069416d834106920d2c05c828b234e44548b48659042a33028dec6b723771da433b46598cb244548dcc215196d196688a80610c8604a4097803101be0fac0c091b90cb21acc8df91bb042a32c28ddd1bd237546fe10a8cb8a37b05bc09f814119aa33642cf8487216a27128ddc215197205bc0db51b980ba09cc34380ad0836107c10a917f99aa434466947cd845e09cc00491b100e245fc03081a505b60d041a4834b01720a2c6dc8129222a35546b9818b236e190c01880df07d634540c08dc902de167c3e689c5015a13943438dcd0cb2145c359851d037945fe0048071236234cc8dc818d1ae501c6038807500ee35546dc81a122fd46e60048d3300b608bc8db8273015a1a1c34586590cc21acc34e91bb1b7235cc8dc91ab00b6046408d82cb08d60d041a581bf0a3a144c6e6847509fa140c6e38c8b21a2167c6e451bb80fe0a2c12181cd1b2e086c65f51b9827232fa8dbc41b083e46d66e490d11b8d46ce02d80ad22ee04828d8c0cd197d46ae06b80dd235546be23584750a3637328d6c0cd019244c465651aba25635528d4c08121a20f9c1ff8cfea34f033c0668cb8a34b06340c98d50a347091c67651a19b92157c715519f8ef619f28ced13119dd466e6aa8d670abe43446b25199809a026235ec6bd232f1dec3635195831605c4056808923271a1c3bc867aa3232eac2dd8ba48d23106c20f8e2a8cd31bfc05686690d21463e330918d8d1602b28c5c0ad07521a2c8c4c7690df5461e02e805f1b8d46162af8363075944c603d9130a307180c2fb82f306b60d028c0c36308ea0eb28bfd111051645f60178242a2eb0a2c1215171892a146a8b7c41b083e458e6f790d11bd9293e2cf836309ca0f8a4aad0d11c610026004914f225a08bc4aa8a4f1ba9458634e8118a213035c06e912b1aad293e117800912aa0a3c03b8a4f06b60d041a282cb05d606240d481a122c138268b780ac949f08bc0048de512ab453c896828f00c6190c16c8349040a02dc0c481a9034200cc0e181cb03060fac7048a4f1af235646798d9d1ba637d46f7817109ca092c4aa4a4f80b644248b18a4f048e0924676516380b6458c6d751098c86060c6788d9b1aae35dc6ee8de1049a05c427289549c13069405b912d1c1234d2004c28f00c600240e59109051e08bc8b88189035206940d0835b06820b2c8ba517ba2ee02b28bcc7690d3945d603d915d22ea37928bbc69d0ed21a2a8bad16922c334ec664805b04e603346be8d5b22c204e406e868d219204628b9c221199145c6147863900f6018c060516f8d1e0a9c36ac6670da945b68b68d6b033634aa8b6c193032e35328b5c59f1a8d45a603a80771aad459e02681ec80130a3c03d806300120d2416c86390181457e6ac81931a6d0d0e3bc869880130024320828f00f645741318063045e02cc0c481a9034a06841a1807704f2459c10282d922bd459e6ce8d311aa635c46d980cf0842459c89e81391979459e03d816d02de02640258d12a27b016c89e5127815a449c339516588ea04828b0cd3b1c0e016c21080aca28b0a3c031910985b208121a1c28f00c6081416c8dd480131904147807b22ba098c117801d005e00cc8959161016606240d4809d01320fac1f6816d001206941a14009805e44ac0e18641051e4574131807704f2442402d800922c635646fa8def01ba1084272859f07c245140ad46b18eba1ac28b1c21b048e3354527c27900ee106c2cf8a4f04661b1c32e8689015a033c6a884e51b1d)) (q (ReplayFast.packedGroup 6 0x60491c923b00de19dc3b486b7246a36fc6be8d1b05d6062c0b78dfb069e06da91ac6330605487618180df0c8636fc6d08de5039601440f68259241b060c0834e058bde17fc32083031b7e36846be81cb027e051468d8e0501be48328d1d1b12446469491a8005060634ec09a8d1a800b190c0c0923b247246941658059243a01bc00286792192468a91dc0cb018a35e46b88d8d19d500162f785ff0c8234cc6988d37039600140f681ef00aa153291cc0390076344c6708d8d1a3148768d280591a7635f468d921d234548de037875d0cf148d603a92230596016430185f706060bcc6d08de51a7635f40e5805101ba032c09c81ed0232091412c869919ea1de40b880390cf6021a002c07505960164122825104b2001416c8d331ae633bc91780cb02e200e434f80870eba1a02002c059246a34b4675922f018a001291ac07500b2032c002922f19ca05c401c9233810e01bc918d1bb0cfd48be06e8118800b01d402c86990d3e1de43ae86730d9601bc002803919e233dc13b922d861608c2915c6330442087c10c922324560c0c6f2522ba3da18cc30185f7243e0c0c1785229954e0c3c5b75227887613f4274522589fa324a911c2fd1b7e36846f2922180c6127a90fc1a1050a0d1290ec0cb0d3200ec3bc867300dd486e21c844ca4330c545365217925e02b290ac2830181484e03e864305060acc05980d102ce457688880e1030d2e568f686030bee00bc0e5912b05ed237603e864300360144026818702d11a0e3418a7890df0c4453c46eb8502090a341c30d151513fe02c91fd23da01f408a82cb0c0617dc46e834b242602fc0c481a103460bdc8ae8b9500d244fc645886f0d0604fc09c8d0b2412353469a80e104ee05a419b816d0dd61ce434786bb015a13fc0de468380b247b403e8d2d1afe363c6bb813504ee343c19b80e10dd605a439c816d0d1e1a0c0568419083a473c6c4513f8342068c90a8d7f1b1e193c89f8d92a42b47b40d081a3027248246a6864f227e353a909d1fd23ce2e52908c059019606340db8119241f45e435b51e7a22203848f691e71a16481609f8d2c91bb47f408a920511a20c3446e5205a3da01f42f786030bfe17dc32086e3059e0884908813f0272342c902920f1a6d48468f686e3059e01f42f786030bfe17dc3208d791a5a04d468791dd241f47a407082f702d60a0c059915d0566099c0e5920d80a207cc086845d0a99481e1108d58a3fb32dc8fe8d2b1aa204e45ca5203855a07b28fecd69022a0b7c6ad51e59aa646e60688259056546c61818d5aa3330c3c4c34d8d80f6034412c91989ad308646aa4d4b83a60a241214b9591a20c3c45746658d9a005439c866496f70a0c102492f8eba1a32371c6e31a5a051465a46e3827a04ec65c42cf9a96363409c8cd8822b0b3c37182cf022a0cbc90642cf822a2c6c8fd83211762208c167892f1a562dec06f8129034e47946b54b7b859e24bc69586430bde180468691fd1ad6069c8d88b950a26121c2318d6916f612f446851b1904646e45bd91b1025d46e63218181237223428fec92f1762045458d91fb06424796327913f1ad946e607b8986a363190c2f7860123f944fe1ac911b850e299a497d1ed059e2ec408a8b1b23f60c8449780e122220d6405f81a31a9a193c882cd4f14cf176c2e8492f859e47b432185ef0c0224bc2318a6705fe480a533cb8b1762135426c8b830a264792497cb7b23da0b3c6858a7901f223423e6c43909864412336c66d0e39127e1418a26859f234408a8b1b23f60c8416787cd1aa10b3e58788d1022e2e0c0898b8b1762180416780e12222068c1ab849f05fe135c5b48b9500da140466d42cf859e2344687813919610b3e53c8b0f11a2045c5c186430bde1804078813501f22dec23184d505fe332208ac2cf022a48246ae8dfb022624bc68e88d1026635fa497cb8b1762180407091110346385c28385011706127c5ca84d705fd045649782cf161e29e41a088271046299c88d811511a1446e3218d0d0302261c07a88d094cf19048ee8d5b127a35645338d5303c6083c8d88d5504c60a3c8ae4a67a3ba24f46ac8a292372355249ec35306810b3e16786e3861e299a167c30d0dc60b3c6fd892fa27e06846ad42cf8bfe17dc167911b06a624bc1a4828f05261cbc0fd920723ba04542b8893ca40f46e46ac492f859e06840d281a91aa234ac6b582ff125e1f3609c8cb6859f0b3c9048d5d0f9a379c6bf8789240e0bfa3c4c07d02d61e240b352078226068c70b892f0272332a3c4c643005e006c070878903d91f3614a83588f1309640c3472f8f9a36ea167c30d059e1b8e1878a8a8cbb1df439742cf861e483432e8afd0c420b0437182cf042e084c6d08da306a63672371cad70c42190c37186ef0f12195427d85070a022b2c57184d70a5d197618785ef0bfe19042c8854f15d904568f6835303420d241499207022a479c32e8cc4a40f34b4903813f196948361878afe925f13ec2fb8601128624942808507125e246c26b849aa4171a3c05652099aba47b469e5207a40a06948f682db0252037c68652059a56477468552039a7648068f68d5a8e2f1df438b51ff87d638428fbc2431bad2c6e1a58b1b23ee2ec28fec4d308c547ee58d8b5296830d4c6ad4b1b96360c8c1978be296372d041938b1aa3f317442b851f78656) (q (ReplayFast.packedGroup 6 0x29c24f81a1031202ec02c80870cfe19f43b4877b0d3a1a2408f80ad08d611d413b82791c1e38642b583b4a4a707dc053849f034606840c480b3017e02dc02c8e171b1e3784065813900ee09dc92980ad0d0e1a2c3bc87690cf61acc34e922302320d2c1a880d7000603646fa81691a4e0acc0b691e9048a021c682525383ee068c6f08077093e363c09c80bf016e494471c90d107d638c40188367083e05a47128e4302da00fc1de91310ba234142ed8e05049237d2928c0bf082e106c7188e43248f15ac2e940a7814e068c16582191b9a491c10f8db28653167c71c40a7893e08640d08189017e02dc02c80a7145237046b98139236a493c5138db923de090c122802f006607340b483eb1b2e05b46e4807906521dec33e808719de346c10d8dba86531a2435a80ad065206da513c219236a06846e08a29029613fc0c480bf00b201dc13b80ad0d161da437d8a271b92167c6e885d10442176c6dd524f807200ec67791e91a29492e02c803f079201ba513c219236a127c05b805921a20fac6e3835d06ce11d41d383bd1b85029e24f80bf016e07dc51380a70832108420e911f23a2174c2e8856b1c5636141f383eb235204e41fc85db006200e470e8ded02d20f24124816d1c0948f613f8de2944f087c513522b8b3e48f2513ca270df61da434582cb0342062402c92472496368c6b8807704ee032c0564a278596127c05f80bb2456087c513924d816e01646d790d107d636ac1ae836708ea369c1d3524b83ee491c6cd522b83ee0b2c0a584ff2456167c9239249843e366a923c0bf0176289a915c2cb2456127a51ac2cb017e02ec51a522b817e02ec02c82050416072c2ab9181220a087c6db51058ad6087c6d5449fa3da4414165849f245549161de83a8a487155c1035105a3da4414915c2211a6d44168f681a31a9a48ac0d08d3d043234cc0fb8d3504ee34b4065818900b201dc056868f0e721d7c346875d0dd202fc05d821f1a62072c1038557220a062405980bf0c9e172419b85d506960aea24fd1ed043234cc05d849f043e34c2920c0cb234e35e291fc421223d48f65338d92a4772cdc1938b0aa47336248688d84a46f1ae434f8189016e016409c8119023e035c27e816902da06e291ac68d0eba1ba2919cd7702ce35c2911c189016e016409c8119036e035c911522b883210746a390d11a89488e0b68168a43b379c1668d36a2b3062405980bf0c82099c6b891590565481614291f0a3f303740c9807706160b340ac922f22f21aba8a4cb1b16a51b3639c86cc9b3b36746e9807f2291476616d893ca327464c6b64167839a059a8eac061034e121c09551938616378a8afc3eb1bdd45160f9913f839a09926fdc2811b71368606f912e8dff1bb437f4d1b80f6094c11f4d13861e25fa686d1930159342e0268255194f07340f64ba18d1202b2331c30b015a198c0ac4a29819635ca419c0db01b235548f68d328f13374c1858de683ef01fc6a5416780fe094412040058b3616142cb85910432087c11086431bf60d2c0fb8167106600146aa8dbf1b2e36ec68a83531b8206046b981951b1a04fc3c4400585960d2c02c8a2905be0b640028d591a32457c69b8de701b600ec09a81190d321a743bc87690ce61b9c03780a5018a0ccc679830b00f64872002c34b0c8606046538b95174200148ea8d8d1aa5329e6868d0f1a1604e40024ba185962e540028d2b1aa203649084b95826a4812514cd5b1a360d5c6be82eb027e0012419c6331066018c5d38b9490670bfc6df478982de28a20b3c1f7069618cc02c807d23da059c5d08dbf1b2e36ec6998d1511ba24f401d81351b821e246b98199017e032c419806f055a19dc0f68769005e1adc0b4816d036d2e8603182ff172b368424f8de482cf052c27f91ed00fa17bc2ff8641172a352c0b38d311b3a153c6898d9b026a2e8446682ad22892e5630185f71b7e36ec1a982f682cf23745ca81ed02ce09646f282d906b1059e03e8d4b0c8223745ca81ed0c86061c1328167055a329c469830f1161329e0a5913f186107de31985ef0c0617fc2fb864103ee01f40a591ed23ba47a407084ff02d602ec1ab82ff05ee352c65388dd172a043401a81f307121532653c5ef0bfe1904698854f1ae2366c1338ca7027245161158892945301646b98cef019606dc01c92370d7107de31981f723f228a46ce8de51b7633d60e5914494530d2c1a98d5b1b7e36846be8d3b223228a48ec825901ba04e41658cf502e248428fcc63303ee180c2fb91f906aa36fc6d082f1244147e631981f70c0617dc5d382cb05ee47e41ac521d9a96374a8fcc34b0c8617bc2ff864123f20ab45d0854f0a9a07ac12c81830222117447a82cf8dc60b3a5d0caef061e2e828fcc5ef0bfe19048ec8d531a62153c6b880dd194e04e490881531245476602891d8994f07bc4668d31027235c25d3c63305fd20ce4198ba7167a0cbc65348338bfe17dc8fc41f783ee46c417f8832a363037c03081a5025107de0fb82db05d636fa0fbc0df0c8617bc2ff864110660b7c6cb8dbb00a2041c086818300f6096406881f7013a0e2c2a6483381be01842f785ff0c820d546df8da100a2072c0f681f3021a0ab42a68389106600d26fdc59b0432087c110922b1bf5468e18581589c0b016406292329bf718cc8d8922300b2190c8d18e05243a) (ReplayFast.packedGroup 6 0x2e3a114cb1917a20cbc5a64071853208643738071059624f46df40718dce08a414c8219035237348da91ab00e2029c6aa81390196062405f8059245e484434f81710eba33bc3468d1b015a36e413c8a671ba11b9e10c8677844236ea14cc2190532044c05381ab045204e40c480bf00b235546e080dd245e19dc908869d19de05b40b787691a2a1b9c89087811b7209dc419c30b06650a6608980a7035608a414c8d551b8205cc41947819a3609543c048338cee33bc0538d550272032c0c480bf016e016432b830b1b72090c68d81cd0f03477c6dd4677814e355403a82290272032c0c480bf016e01640b881b70cae1ae4185875d1b721a0411f82450072021a32bc0dd00ea365c0ac4299814e04e40658189017e02ec02c8643059a35748f2807501ba0a640b68181030620cc0db804b06b21adc35c8d1b0ed21d746eb865f0cee1a743468275023602b4235865700de00541d0835d22c1195e05980b7007a00fc6d18e0d04b21e0214cc2cd0cad08a61a5822905960d0414c82cd1066195e8f28656a2c30ec470746579b4e029c6ae80dd00ea044c0d581390196062405b805923d601bc33987790cae1a6400a811b06ba11ac1f585131c2214748b051eb816602dc01b8039007e33dc8ac8e0ca2c3029c6ae80750196062402c806f0ce619dc3bc87690cae1adc00a81b906c2458470651e5817e02dc0e181c923ed369e08980a70356369c70683bd078e383c70a91cd890a45ee29585129b4f029c6ae80dd00ea044c0d581390196062405980591b4e046c34c87790cf61acc8b081b90a3a10b41f6840b239a33da8b0c0b3016e05bc0b88d1d19ee012c8acc40b0135369e05d846b0a2614ac70a847122b2383a419c0a705960d041668d5d01ba044c0d581390196062405d805902da369c0dc86b70ed219dc34e8833023611ac289852b1c2a11c41e38e0f1c1a45661b283b09b4f190c053818305960d041668d5d01ba044c0d58139031202cc02c851d0a2611ac08d86990ef219cc41991591c2a121470783bd1b4d456628e80b3078e369e216840b1c1920ce32180a7030605b41658341059a357408981ab09f604e4065805900de00f410a88332439365e35786ad0ed21dec34e86b5023628a60dc846b0a3a144a14cc34b04520b2c1a081391b820c8c19588d6845304e40658113014e062402c82290432355403a922f0d321a7c3bc875d0cf61a3451480ad0532087c6cb4299814e355403a834b019602cc05f82991b7636341598cef048a285e01c8a16945302fc30185ff0bee46dc8da8dd11b9a174c0d482f71b8248ec58d83d91b9243442ba4a278aae174a50bc171010d127e6f181671b6d0c962e98df684530d2c0538643030608a424f80750c86029c0c180590272062424f922f0422085434e87690d5e03740b680bf064a056c0ac84e5106636746fa822303521e22419c0bf1a3646e46d98d9b035247e46d1449f814e02fc10a821110650c960b681390196029c0c48059064a1d7434f86b9245e047c0dc8d6708d6147486885131aca11d46b543258272032c33c849f064920ce8f28d58893f190c0538183226200f405f8daf042a127a192c643014e060c0c080bf00b201bc10a8211064a36bc24fd1b91bdd0c9602580b721a20f9c1f584011b4e025c88542298c86029c0c1816d0272032c089818900b2355403a80dd245e1a7c34e875d0ed21a34357815902b608a48988dc8845301d40c486030bee13946e681a905ee370458d832507b202b2053c189017e02dc30185f723da06840d18219093e029c11482f7145237046e68d73249e289c6dc91ef04860914017803302d20fac0b68dc900f220cc1a8923b1b7648dc68d875d19de1a0404348338272493c51481b724221ae4419875d1a2a1a048f4808719dd08a60d080bf016e19040fb925322b208a420c8421083a447c8e885d30ba215ac6c28e0f1c56176c1f391a922620fe41ac82651bda38741a882490792285a8acc07700e601e46788b95a2623772114c1f7014e127c0d0818900b208a46eb8d77019604e48ac80ad0d162e543b4800322c145660fb80bf04fe09c46f18d0f94ce374a5cac49f03ee35dc09c80cb0342375c92980a7031202cc05f80b700b21a1c34587790ed219ec359869d0232488c06b834b06a205a46e9816d0566496412280868453127c0d091ed031202dc02c915904522e5409c8d7f2456343c13b803901c202b40b4868702da1de433d8087048a092c92b8d7084534564053849f0342062402c8229000647ac08c827722f508a68ac9253014e127c0d08189017e02ec05b8059045205a4017803101ae0fac08c869f0eba1a3437e80ad04ee09e41038e111c32155c2b591811c1d456606591a7018a45646bc4229845249040d0822924b605b492980a7093e052c27f818900b202b4343868b0d1a49643bc87690eba4954359869d0dd20924115811f1af2379c0dc85030671496e13b826d1bcd08a60b692530342062405f80590452456492c80ad04ee09e45338e18a4b3029c24f818900b21a1c345868d0ef21da43ae86b30d3a046408f80d9245648dc91181b90a060c345c7522b99d647a46875159829613fc05f80cb19d644c49158d88845305b40fb814b09fe062402c8083018a49541228229049602b434387790d66456492bc1cb11ba07b292ac0c524a6)))) (q (q (ReplayFast.packedGroup 6 0x1da434e8d7d1a760ccc23a8e069b4705b40f0926d23560c94053806703ee45a40c480591bae38646bf827902de05c40568d1d19ee1a246c691210ef6368c122865b0d8e497a6d9c0a700ce07dc8b48231046a071c6db8db30b3e493292ad26d2356019c05380bf017602dc93c83eb24860d9c6b0515988ba138a6cdc3ed07cd33ee09a811a8f03071c3c0433380b204e408d41e1814e019c0fb916924da062402c91ab247a02b434587690d3a1a1c3bc86b319f649e41998de31bba35dc93981e10cae49546f041e186c61a243bd87070cb61a1c3bc86f124da0c94053806703ee45a405980b700b205b40b78d8d1a2e366c025803d22b2026c6ec83ed077a0f741c1815103c20052199d1ab19f649e4053806703ee45a4936818900b248f405686890ef61b1c185927d04620914199527da356019c1cf80bf0176070c2ff85f70ade081a199d1ab19f649e418580a700ce07dc8b4926d0312016491e80ad0d1a1d74374839f064a02cc05f80bb0bfe17dc2b7820b05660b2c1a58332a4f70d2c159527980ce07dc053927789fe49d68f08d6c87c7167c1f15159816602dc8ac4657814e019c0fb8d570312016432b527380ce07dc6bb80a71aae062402c864319e2060c0b892711bc2195e0d38d35027248bc32b8323036d49c632784e5139148f613b923c99f749b48d580a700ce07dc8b48189017e02ec05b805907ce0fac1fc913107da33ec6f18dd904fe490c0564cfba4da029c03381f722d2062405f80bb00b209dc05692431ac233ec01c91951b05490e34587690df60d740198059077a490c1d4526f85960812936d1ab073e019c0fb80a70312016420f841d0d2235b46f1822f1c8644c470c81a71a0e0c2c6c98d4f02e249ae09c8656a35746ac192526987d63772933d1571c0d49968ab8d3a864b019c0538189017e01641108d59064a379c0d281a9001235e469b8df50ba6491c09c80dd0aae37b41e1841d08ea046c86583aa864b019c0fb82211ba6029c6ac80bf0c860c2c192916f1bee491c6f683c3082e37bc8988d79030633cc931c17112fd0c9603381f70442374c13b80a71ab20c2c8b48189017e016405686890ef61ab436383251bda43446f792471bee457e2cf8237046a003c18f815887b709dc18580110026057c1ed8236864b029c03381f722d208846e9827703120164056868b0ed21bec05b83c3064a0ea41ae836322bd0c9605f85570ab20c92930d0d11c71497e03381f71bae029c8b480b700b200f40e3801504660d7492ec59f23fd495e09c9210a48b04e491746918d2238d420b8e3aa477385c0d38d3ca46b1a1c0565233a2623842915c3510616280233bd25b04e2375a033c2190cee02fc5338066a3f303342ed8d7880e3106420e8e1121a2383a033c071034a019c88fd11f04fa09fc6e0511f9ba209ec70c4067a46a01c40d291f9017e02dc0338dd11b263864721911f1bc6090c0e682111b6d447e0538d6d00ea062402c911f015a1a243bd86c70d5a02cc05b830b039208c4122912302b2057400184e51c760f9c1f69195142f44c46834067a46a01c40d291f9014e019c6e68e171ad6285c6f0830b2456106c20f895592aa38e2915ca171bc207240538d6b00ea062405b8059015a1a24345877b0ed21b1c37d82370b3e38e486883eb1c620d741b3855f248a389250bc0bf016e090c0e682111b65019e91a8071034a062402c8421142e0d64033923300ea02b434587690df648ac92b8d731b8237246dd864f2475495e05f82150422367291dc35109ca2f42919c0a71aa5019e50b80a700ce354e6aa82151ab1285e2109235014e062405b8059142e13fc6aa8d5322d2355c8f080ad0b3e43441f5868b233635941ae83670ed2358437d92449aa7029c676c1670422354a50bc067142e35cc1089232942f108491a818900b201d4056868b0ed21bec033922b0d1a1d7439b86870ef219ec03881a5014e02fc05b923b24ae49743278ced09ca377411f8d1b048a285c680525d80ea02fc05b8dd7047e346c1228a1719ed33b60c480bb0bfe17dc287846b19da376c92cc571076933b605380bf0c86346c0b38183139205c41088ceca4af190c6e08dc91b72193c2728d1b030633bc0b889c8a477108491a818900b201d4056868b0ed21bec033922b00e206942ff85f7073e15e491d8dc11b92495632784e524a70c1c5c7523b8842062402c8075015a1a1c3bc867b017e02dc2af923b047e346c0b382450422285c676523b9bae377432784e5191148ae05f80b700b20f3c1f5803306ba0d9c1218dd91b7248e48e84067884248d40c4805900ea02b4346875d0dd21a2c3b486fb0d0e1de433d8071034a02dc91590d107ce0fac1f6835d06ce44c491d925300ce33fc0b891cea4a701d46e18cef007e05c4044406780ea01642af83a900ce0ef48ca8cfaa47701646b98d851b0648e62af9244a45706248fb92392456384291cc64f06160d3c19a51f7a3ee35fa91bc59f171548d603881a523f2029c05f80cb019a03146a88d7f1b1e364c6bc8ceb1a3644c46bb91f79b120c2c2cf84e5171501c603891f6a4571394911c59f06122e2a8fcc071034e47de10c8d32a3d7106c20f9238a3cb48d405651ab817e299a8b0c59f1bad2c660d48d7e8ecb1df43b285ea80e308640384781848a08c2038c0711ae50a6691d83230656) (ReplayFast.packedGroup 6 0x62402c80ad07c2455c0d2822f014e019c0fb91690312016405686890ef61c1c0558d27224243441d8801101ba0f8c6a343b1a242349c6be90d1014e019c0fb916903120164056868b0ed21a74344877b0e0e02ac69d833308d60ec41f18e02876302ec1ae83b0a243053c7004d2780ce07dc6ea43e18d1a1d7439b86890ef61c1c36386ad22d2062405983e102ba056c0088d270616383c70c90d107c63842693c68d0eba1cdc344877b0e0e375c8e88de11bc60f7432783ed0a1a147421643e1831202cc05b816d1a4e445c8908e0f1afe43440b781711c22347467b859f00960f841f6809aa2430c2c3c08b8f17164344194c64f0651445e6c98e1922460c2c122815f001e08c2693cdd71aee37846f1864f0a1a06bc4944a298616167c18f82348d9335342728d468157053c0338189017e349c0d481a701563504514910502e6434492391f30616365c6a286c89b2f353c20d8d469a8b01649354173834e06a40a780a700ce07dc8b4818900b236146a2817301ba04e46cb510583ee376c9238d229a83350413b82791c1e491c70c4d4183ee375c6ed9247247928a60558d27034e06a40a780a700ce07dc8b48189017e016405686890ef61ab4363817321a2491c32b8a2902b2003c06e823722d6353a514cd270156195c34587690d3a1a1c3bc86b3035213ec0c48157061628a232bc68b0ed21a7434387790d6606a403381f71bae195c6bb41739a8a376c70780dd234502ae69381a702e646ac05586c9a3d6364a055c06703ee053c69180ab02a2054c0b68325014e45a40c480b3017601640b781711a82106c8d48d471a4a34047158d8d224236bc122803d038e08c436487690cbe1a7400a833306ba11ac1d84d4182e202ac0a88153223a448c68383d907a2091412c8b75046a36dc8ad86c90ed2197a691d1d10836378a0b9cd270352019c0fb8d4102e62c6691e928082e7349c0d48d4102a605b40a78325014e019c0fb9169031202cc05b8059015a1a243bd86ad0d8e1c1c6d9878121a205cc6c98b191b120f6c2cf83df046a0fb40428245013e33aa3c0c16d1b0a05bc0b88d2319fe363489087811b5536ce053806703ee45a40c48059015a1a2c3b4869d0d0e1de4359814f064a375c8e88de324e636349244d4182da053c1928067017e174c9238d8502e233fc6c691049a4f053c19280a700ce07dc8b4818900b207846d18d41035648ec1178279015a1a1c34587790ed21acc34e8d271b66353488b8d8e9b67349c03381f7029e07840538d41035648ec1178279064a368c8b4818909ca44f48688d891b66351a89ec14f014e019c0fb9169031236146a28db3827244f2693c0a700ce07dc8b48325029e368c0c4805903c235040d5923b045e09e405686890ef61b1c0b681531b66349c7184db382a605b4053806703ee45a4192814f1b46062402c81e11a8206ac91d822f04f202b434587690df61a243bd86c709ca49448688d891a8e05bc0b88d251a02363489082451b6549462728d851c5649360b891a8a4770c9403380a70356455c0a780bf248e38026a0c067064a053c6d181f703c2029c8b4818900b20694527830b04ee02b46a086890ef61ab436391ab02b2003c1188237048a48ec7188e4321a20ca291dc0a700ce07dc8b4818900b202b4346875d0dd2053c19280b3017e139488e864f24f60cd26d1c0bf14ce48fc718925124c135060b6806703ee053c0f081a5149e09dc18580a722d2062402c80ad0d121a343bd875d0d8e1ba48d58d411c62390c693cd8f21a205bc0b88e391a4e34142cf9121048a08d26a0ca4f04ee0c2c272911d0c9e0cd46a08d8521a247da6a0c1ad11ad293e7078e1721a2139470841e1a3a213946f0414f814e019c0fb9169031201648d5926d029e35b46ab925504f202b20a7c1e12356019c0fb814f1a822e2c52781a91bae386493e859f1c21293e0a78d4117162e3c52791ab073e029c2ff85f7035608bc2df856f171135060a78a4f03c2062402c8da31a8206a458c926b1a793506527926d2356029c03381f722d2062402c81ab045e3504056827924fe037469a4d419a82368e527926d235605446d181a924fe49320a7c14f149e078493691ab014e019c0fb91690312016491d9265015a4a0c1cf85f70c0212840d5925f045d499652781e1064a029c03381f722d20624344877b0d5a056c06e92651a7948ee0a78a4f03c249b48d580a700ce07dc8b4818900b2055c91d80ad24fe4a0e0d492819bae09e470c527f80ce07dc0538189016e01640d5822f04f235dc69a8de108ea13941998ddd0d3e0fac3ae835d06ce1bf41d383bd1bb148ee0f081890d0e1a2c3bc87690d661a746a084fb035228a658c923b027228a41994d418d161da434e86870ef21acc527832500ce029c0c480590356455c6be8d41222f04e40db9117245d3506527926d00ce02fc05d80b71a9a13946a383eb24860d9c6a04a4f83c249b48d580a700ce07dc8b4818900b2044c0d2923b1bae386413c80ad0d121dec383927d149e384293ec0a700ce07dc8b4926d031201640f091ab1c32375c13c80ad017e02ec05b83eb24860d9c706414f82a6053c6d181a92356368c11781a5073e019c0fb85f70c021284926925f84f234d46f0847518c6170c633524d9b460694192806722ae49b405381f722d2062402c80ad0d16)) (q (ReplayFast.packedGroup 6 0x1646f18db91bae09f41c18d3b231e0c921c1c1f11bae0a148ad43258d3a019c1a482cb221234d48f18dd483e30d340408021247e065c03a80590c820fa413583e707d60fb4019801f06ba0d9c41581f7050607846ec8dd3007e0ef40668325015a020c34382650ef219ec378808b0706296c2a081f090570d341f4826b017a20ac1408b9b1c0f44c48b54b9b804217dc1a690d10bfe15e404083eb00620f9c91f819700ea019c02c8601015a1a343ae86e90e12193c1838bb106722eac16585b9176a108c5cd84fd170a04a425047098e123742415c0211056378a1f4c34d0102008491f819700ea016469d83e900c607dc0f0923d015a42c46ec924307d534ee0408067018603141928243004a03021f4c0210642447c1a68081247e065c03a8059015a1a1c3bc867b07d22e54415482d8072022a415c64f004217dc1a690d10bfe15e40f08db90abe0c1c5d543e9810201d46f1823f0486091401981cd07d236dc1f683ff007a022c683434d89ca20ac1a68e11051e0a1489e434d89ca20b46ee882b04d6008471d923f032e01d402c830b0c9e34ec1418def019a02b4346875d0dd20d3419a4d3b8042139471d864f105a3774185882b04d648fc0cb807500b234ec0568daf80d2235a69dc4e51b920724327830b032e01d4344868d0ef61d7436386e9245520b6415826b0042139471d923f032e01d402c828b050238446f7864f019a02b4346875d0dd220b419a83511b1120b641584e505160c1c708482b8042139471d923f032e01d403380591b5e377413c882b1c220d24165882d015a1a24345868d0ef61da43ae86c70d3a1ba49178e06905b032c6c4482b9bba0c2c327882d1056030406a8d3a9b5f13946d7522f85d61b249228d889c0f019c6e4922f1c22381c1a2522f9b92072413c819700ea0c2c327922b84620c5c19a4daf80fe352c1218dc9039a08446d74e07842a380c1a98dee8cfb02041f580270cfa1742010c0211c0e0a1c1488df523f308546e64e07804217442ed82211be936ce1a98e069b4708846f340219b660a44143826b017213940cb802100ea455c86883e722620fe41f5835d22d647e42118da307860f2470e51f98b9a155c8d191f79b8e46ae10a8deca347016420e918f22cd45ae06680c519e5459e02c86fb07520ef46e182151bd1456e6e982151b71455e1488287227b37bc891c2151b91368e5b7850116c5360e2e885db1b4508b603f8243004a08b269dcdef1bba0c8432080d31b120d646808265146b0924915467d8102360c1f3422d8c8201fc11f82430182073469d4157874e01c6235812a8043054c0ab822d00e2008405e82930cfa385a010cd4d00ce008470b8349068a0b2c1a592571b1d0086185867d1bc20094010824280e3054c0aa807500b228d46d9826b050e0a4c14683b11bae01c46f380c50072092468680869b67019c2e88db3224302041f383eb084e445e01380c09b6717442ed84e51b4708846f74d45848e45ca51ac4e5061628d40128021004e02f41219268845b0184116867d1c2e0a4c8f18e068cfb019c320830b1a8a3782116c06100ce139451a822d149e0a4c1a482eb1b4e434410c8dc8845b018451a84e502ae054c0aa807500ce01641cf841d1b46369c1d88e11018a00e404083e707d60fb41ae80890cfe19f43b4877b0cbe1a2400a822d0159369e2ff85f705260d242e982eb0ae9368e0308067015637746eb808107ce0a4c2e88d83884e030251ac0670c820c2c51a81e11a8b01fc146823f048607342e880c10bb634ee06982689a1f01fc1468b95848600cc1f54a35861610741cf84e500ea01640558ddd1aee0c9404083e7019600e41f6919504d609c468740ab8bfe17dc03f8d4b051a029e2ba85d280cf02fc05380ab019a03140338d5919ce44c453392788ccb174492385db1bd9195e72184751a9d0f868988d048763385c67b84e524650c966f08cf109ca2e520a7c5db1ba5019e05580cd0196019c6bc814f22ae35f20a7c0ab0196031467591311b12019c0fb8d77029e364c2cf8d7f064a0c2c1b08b8b1b060f542058b74864b02ac06580c519d644c46c4806703ee35dc0a78d930b3e03346bc80a5014e45a46bf91f70616363c0d38d2d01ba0c946b881cb04b2459a192c059007a071c3328236829f02ac06580bf23f21742055c067014e02fc0a780ab1aca4344923927882e70c2c0af40ab8156053c053806703ee45a40c480bf00b20ec40d481a71a8246ac192817321a20f8432b86ad0ef61a240568d9723e60c2c5c78b8b1a8a17046c9465782b6057406e830b1a790f8605f8067029e06a46a080a703ee45a40c480591a46195c0564325a3560ec40d381a90156053c053806703ee45a40c4805902da0f84192878121a2365c8f980dd06162e3c5c5815f0b821abc6c9911d0ed205c409c83d30cbe1a74683922f16e2456c51a47819b0a4934348432582da0f848d580bf00ce053c1d881a91a82069c0558325014e07dc8b481890166016405686870d121de43bd86730d5a1b1c38391170f02434469d80dd02be0c2c6bf8e111b4e04e41f1800700dd34ee69e8d471a4f0f6c1f147819c1e0c2c3c043e1a35602fc033814f076206a46a081f71a4636ca1d8c06703ee0ec48d580bf029e35041178279064a455c6ea43b1a356019c192814f1b4602ac05381f722d2) (q (ReplayFast.packedGroup 6 0x3902384c06700b2146c28b846b074e0eb41e085570ba614ac72043e1832a008403a882d010243441f5803307c22e0c6a58d0f04860a048fb841f0e112e0e04083eb06ce019c1e783210296190c8e88dd9083e0ef46f191310cfa33c40c182871aee0d640b88dd306a2263a1f0c0670a3611ac04083eb06ce0d7401990d1064201641f08d4b1a1e090c88f8281015a1a2c3b486fb0e1247dc02c83a7075a0ef42af8dc287c3019c04083eb06ba0f3c02c91d107c21bec3b4868b015a09ac33e923c905b0084033814f105a2e0c20f86910836348c032807f1a9646dc10a8def05022e525c1c82d04fe0654010807500ce0164056868b0ed21bec34e8b8303ee37745c28ddb22e234d428d80dd08d6121408d813d1bbd2e160fb836307c3019c02c851b0a2e11ac1d383c107c12e0e416802117062eac5c28021032a09fc03a8059015a1a2c3b4869d1a3634ee03380591b8e45c4699851b01ba11ac242811b027a372a68dc27f00b202b434587690d3a0c84033851b08d646ac8b88485042a325a1d9c5570765325e02c921d1be634dc09e811e970b09fc0ca913d00ea0164056868b0ed21bec0338363170a146c28b846b074e0f045dac52b1b952e161b18059015a1a2c3b486fb00ce2e125d5c07f00ce2e6e1408243004a2e5606a80c0970709fc03a819500b202b434587690df6019c6ee8db9172a376c8b88b831a692e56033805906c62e162af849f075920b6010814f0642019c30185f71bc638ec03f8d4b1ba220b434883d922e20bdc6a78b1b01ba0b346c98b0f02a6495a416cde300fe352c6e88321223e065403a806700b202b434587690df620b471a91711a9e2e0e28d80dd059a11ac8d9482d80ce0d8c41683c11c82296e2958516905b019c02c83a7093f11ac28d43359bc601fc6a58dd10422127a0a7c19500ea016452d81f70522491c2e88ddb105a0cd437d87690d1602b4138814e94b7019c88d86bf22b520b60f880ab1bb507c61cf841703e12076138827b1b751afe146822c866b019c28d846b0a2e016419a8363075a0e9c2ab83c10ba60a341f0c52b1bbd0cd61cf81f1815637720f0c0dd059a46ca010c02103c207c419a83091c2e0d361a6882c86130f8403a819506160c221f0c0c507c10c26721827921a238c420f808100b202b434387790cf61afc6fa91310612341235fd0d1170a390c718841f04f20164056868b0ed21bec35f8a5b1c8609e4718841f00ce01642ff85f71b9a15e40e4855f03fe20741d582cb059a11ac0978d4c866b07840f88de10102352c6e68b8306692e168688e31077a42c47124b8380ce0a0441541f183c207c40658d8e9453157c5d243b18502346a0f8c02103c238e40f88e17076220b66e6926700110ec60f0834d866a019c1428db3068907c601081e11c86106c03a8059032a09fc05686890ef61ab436381f103ee37842cf830b145208dc007815883e300840f08e43083601d40ca805904fe02b4344877b0d8e37340f88de10b3e0c2c0e4823683e307846e680211c86106c03a819500b209fc05681f1066b08546fa41f180fe1a243bd865b0d0e1de433d81e100ea01641408d1b047e090c6828245038600e4416808707aa054400a41e18042019c1a681e103e20cd45c180c507620a3c415800897070784010834d03e20cd41c18279010248fc0cb807500b202b434387790cf62e0c0048de706120ec25c1c34d03e2296e0338a4f850620aa19ac19700ea0c2c52d82831c0e020452d83eb06ce0d74019828304ee088c868923f00b219040568a4f0d161a34347864f0ed21d7439c86fb0dd21d7c19c83352262099450a8b850b922e0c1508dec970b0b2c031855704112e0e02c85c907520a841de8de894b7296c0628a170c9e36ba52dc2770446434491f806700b21904056868d0eba1ba452d8a4f0c9e0cd489890b1224209945da8a15054237a45b783bd1bd9293e91f827700b202b434387790cf637dc0408a17061309246cd882c83e307841a68021061207c452780c507620a147034a4f80420d340f0830903e20e0c04083eb06ce0d7413590d1247e065c03a8059015a1a2c3b486fb149e0a148fb91a30abe2e6a527c021070601645278dc1247238320f8c08107d60d9c1ae826b0bee43442ff8579247e065c03a8059061607c405680c52352285c3278bab0abe46720f8c26b0bee17fc2bc81970d1a1d7437481f10c9e0ce45d581fb0ab2371a0f8c68d0eba1ba434587690df617dc2ff8579247e01646e88e351c5207c41de8507074d0c261a68067061220ac703430983c200845c1838304f217dc1a690d10bfe15e491f819700ea0164056868b0ed22e148fb8b950706325c2af83091755325e6e08b9b8e5e36fa5cac08100ce1404858912107ce0fac013835d0182459c21285bf0b7a325a5c2ca5b069920ae040882a970700842fb834d21a217fc2bc81e100ce0c2c5c1864f17562ec42dc912117692e0e3848a5b8102019c415c0d5064b445c1f541f1975607ec19c41e1869a4344010923f032e01d403385f70c0207c41c1832503ee07846eb828f06920d1469d82cb05d60d2c69a84a11aee037423a92572366054c5c185c317090c960f8832510560a2c1408dc1042a379a415c325069a1bc60408b9487d316ec2de919102a627521c1c22f1c310c960f8834d21a2008491f819700ea) (ReplayFast.packedGroup 6 0x447c357c0a70042019c28d846b002601d402c8e0f22e2121469e8e1501ba064c09e814d815a45dc08d40a78042019c28d846b0a2e004c03a8059029a029c35783830012107c6f38bab1afe09cc1e0818b028a253e05686870d161de43b486730df601bc00383a68d5f0e7c01080670a2e146c00985f70c0214ac24e8da71b45029e0a68013004201d402c80a70706107c5ba898d0df61da434580ad031635e410a8d72814f0e7c01080670a2e004c05386af082e253c1e08db317560a4c33e494f873e053405386af082e004c0a586430c8209f4149828d1bce38446eb913119ee09940c18d7f02e209244a7427d873e09f2053c5ff0bee09ac05346af873e00840338517002617fc2fb86af07822eac14980a6975714ac70a46af829a0e7c01080670a3611ac03a80590d5e02b434587690df60e9c1ae8363218644f2357c013031609f41498d7e84fb17fc2fb80a6829b0e7c01080670a2e146c009807500b217dc300814d149e0a0c13e83830d221bdc13c8bb5015a2eac3578e10976b052c0c591a51afe0bac1a44bab86c60a0c031846b00ce016434587690df60eb42ab82070056299e06a894a930f134c1ca46f783ee145c28d85f70c02375c357c52b06920bac24e427d8506299a0a6c39f0026008403a806700b20f841c1841f04fa2dd437d87690d1602b40c5814d1b1235fc142882a829b004c1cf83e10706107c03a806704fa01640108b750df61da434580ad029a05540c586f70ef219ec0a58643079e1abc1f48083007202241eb8183130d2dd620f839f00ce146c235851700b22dd41ae8363218646846d983aa84fb09ac13c827d223e0d146dc835300fe03548994b75883e019c28d846b0a2e01641d383ad0782157c5da498d84e609f46dd40138042019c30185f70642004c06180cb019a03146bc83e9061633ac03d898d129646a46c48d851ae601948b88dcb05ee34b46c98a17859a28562cf8b0e931b004c06580c519d601ec0668d7907d20c2c0618067129644c4357494b80c64852357c39f0bfe17dc1f085791b12364c6b9859f14510fa66bb83b119d50f862ff85f71b35054635686c71a35004e01080670c820f84111830b00260f3c04090d107ce145c0a886af07d2293c6f691a9175638640418249223a17041328a1487d3020401083eb21a2019c28b80270446052c321864107d2372c6f691a9010609241328d85030605c44a543e981020f9c86883cf0296190c2ff85f7223a15e48d4808308461e040c1898907d22632357c1510042004c1f0830b083e0a84357480b852219f2150c08107d60d9c01380670a2e0f9c1858223064219046e591310a56108c13283591016208c5b58a0305422d1a411c3c1077a388a405c6430296060c6f48cf31af20ef493146af81020fac1b383e70296190c71483ff142e0ef46c9818324c5054601080670026145c28d846b01020fac1b3835d07ce0fb486883e104ee065403a8059015a1a1c34587790ed219ec37d869d0d5e387401f81511a76293c6f691a90492022a0a8c013010200841f5836721a2019c28b835d0a3611ac1f0827700ea065402c80ad0d0e1de434587690df61abc70e803f0d121dec32d867b039200540a891ce8d5f01641d383c1077a14ac711401387c20c2c0ca802100ea019c02c80130a36145c235851d1b86208c715806522e212146a38e3701ba04f408d86990d3e1a743bc875d0ed21acc36586af02b2202c6c481bf02e20d446808def00f60a0c5ca4b1b8522491a405cd4704ee0c8403386030bee372417b81c9059a08dc4058b130b82085471d8dcb1bdd208e01083e10026370c03385170a3a146c1858277032a01d420d83d107b22dd4411882716362eac3488dd922e2121434c869f084610943bc875d1b260b3c5d680c10d661b2c14181bf046a0a846fb4bab8522381a58dc8271046019c19086030bee2c6c6e58691175637448b882cd05ee2c3a58dc32100ce180c2fb8e1922e20bdc58d835916a538661908ded1b0a0d64706c35116a5381e21185d09b970a1c5ca4dc3873e105c34891571b05004e1f08277032a008403a806700b202b4344868b0ef61da435686c70d3a004c6e18d1b1c5645c46a3851b01ba11ac242811b027a38da6e1c01307c209dc03a819500b202b434587690d3a00846ec8dc30522491c6e582211bd93766033851b08d6016471a8bab090a037408d813d1c81372e14182950cc9370e01083e104ee01d40ca8059015a1a2c3b4869d043234ea5d5ce3522e2353a0f0c19500ea0782009c3e104ee01d40ca8059015a1a2c3b486fb0d121dec36386ad061600840338bab1a36146c28b846b1b66004c1d34db3878214ac71b40138d8e1ab403a8011002605646d7c31f0461346e1858277032a01d48af4bab9a362eac71d82911b052eae1f0827700ea065402c80ad0d161da437d86890ef61b1c356802100ce0f6c6d782910a362eac28b4d1b9a3644f41f0827700ea065402c80ad0d161da437d86890ef61b1c356802100ce0f6c28d846b07860e9a68dcd1b050636bc6c18e3a9b5f0f8413b8075032a0164056868b0ed21bec344877b0d8e1ab401083db0e11346e1cf85ff0bee346c71d8d9b850e029a68dc3e104ee01d40ca8059015a1a2c3b486fb0d121dec36386ad0042019c1ed87090a36145c1438bab88d60e9c295882d8782))))) (q (q (q (ReplayFast.packedGroup 6 0xf8e0108de7032a0f8c0fb82910cca374c1e1807087c700846f38195002601d40338059103a36ec05686890ef61ab436386bf1ba61e243db434d80ce146c24a846b090a325a0afc39f0bee17fc2bc8de71b7637dc6fa864f0abe3222038c07500b2008492d80ad0d161da437d86890ef61ab4111801300ce1e2440a815f01ae004406e83a700e234da19acdf508ea34da194cde7046e37da14ad11f131a45420b9d16504ea36ea010c01300ce0a540108063050605cc19491050cca0cd41c180d5018221642e08852866b004c033878086530a0c1cf882b22361a420b9c0210506019c0b98195176905ce010828303ee018c14a80130296019c321817306520d141a4834b05960bac332822f066a035441580c100f6214c0c1859f0f9236240b88d00866b019c6bb8d3501aa04e406e80c1242201ec0b88cf0865305cc010828303ee018c14a801300ea019c02c86651a8202b434587690d3a0ca434c878106690ca61c180d510560ca406043359bc6375c32780d510b2030211bc30b0c9e2e3a0b9c0210506004c03a8067073e05cc190834905960bac88d822f066a037411b834d0a361bdc2358279236508de1cf85f70c0213ec2508236866b05cc010806705060d2417581f7002601d402c8d35105609e46a380ad07c61e6c344423780ea037423a8c6318ce170c8d9417380420a0c0fb801300ea019c02c911b163202b4344868b0ef61da438386fb066a08dc0b983090a2e293c2878db306c60f8c384423780420a0c88d80630026019c3c08236866b375c1c1882b07c6384211bc013046e0cd2194c3291c211a6614181f700c6004c03386990a361b2c3c0c30b10322e52365c46b00b2376c24a84851a6a377c06e813d02351a667188de11c86434418592371c7105ce34587690df61a243bd87070d5a00840fb801300ea019c02c83090a3611ac52783a70a1e00440b94309802601d47218de1061238e41f1c36307c5143e34587690df607dc5c28ddc832f06540cb8e16804300841428067068a0d4c88c80130a1e0354415911b01823724117807f10a6167c6dc450f8042004c88d822f050a019c1a283532232143c70090d101aa380c060807f10a6167c6ea450f80420a14033834506a6446400985ff0bee0e7c1f0822f0af2157c4288b94813f019c142834506a635f2010c02101aa004c033911b0706027c707806521a2384419480c10502488c6eb432980fe4584429409f870637042ff85f7073e157c2bc884f10a232145c48c89018216ec1408c871bae0aa41158a4c8043004c03386030bee0654010809f0a36145c88d851d06520f6c8689171090a0bdc6cb82990a1e46dc1668b370b822cd2287cdd91c821a643718d930ef233ca1edc0670a2e004c0a586430d2244c4858852b030638743c08e2f078e268a194c0670a2e004c0a5839f083e1a4441590b10a560a04411919316c1027e88d923f1c86107c20d92610d9500860ca807500b2027c88d911f015a1a2c3b486fb0d3a00845ba8d3b013e065403a805900ce004c88d911f015a1a2c3b486fb0d3a00845ba86870ef21acc28b851d0a3611ac30185f703c214ac194917105ee34b41678299037d0ca66c28e2f028a06e4108816d02e236ac6c68cfe8043019c28d846b0a2e01646ec852b105a008204fc01300ce446c04f8dcd1ba2193c06a8b8f10ae2164060830b1bf5027e0ca807500b2446c88f80ad0d1a1d7439b80130a1e0e7c868809f07b60c2c5c58329171d0f6e032806707b637845d5c0d50e5d0f6e03281952236004c2ff85f7014e11ac92c423182e249c204fc19500ea016405686890ef61c1c36386ad00260cd488e80d5061607241ed83dd1032057411883ed010a05b4122809f1a0d143e88f801300ce17fc2fb85790d962eac2af884f190a2e24644830b0c9e16ec6f0850f190d2eae344877b0d8e1ab40ca801300ea0cd418587b7839236bc0ae479b8ef61c1a397c07f050203021f3c08107cd1b2e2ff85f71c6238d42bc864f19122e3c64588570b720c2c6468ddb0a1f0a0403f823f07570abc06042378c9e494a053c64f0a1d00861cf83a707560d741b190c3234238ea009c0670026008406180cb019a03146bf8d7919d60a141a2807b2275008603382370042029c357c28f068a0d2432cc2d906b5029e010823703ee029c0098e0f1bce434458d867723e61aba010c2370042019c28b814b0c860a0c32c834905d614ac06a82cf129601ec3cd818302a61e3a32cc295014e08dc141866500ce293c00991f31a3508de053802100ce145c28d846b029608dc2db86cb0f6e2634295865922e246948c1872f175608548b74cf38d6606fa5d5c07500b202b434587690d3a08546bc8d3701ba0cca32cc5f70c02371c6c28ded093a062c32c8e008f6f1b2c053802100ce145c28d814b0c86180c2fb82850a5603541a2834906a6446417980c1092a01ec6c28e2f19fe060c0a281710f1d1b2e11b85b7014e004c7078cf321a247ca11bc02100260e0c88d8237000b0e0c14985d30ba2019c1a483450a2e17fc2fb852b08520d6c87d857523c6019416780c1000a1eda11bc0210026019c28d85172236029c28e846b00ea37047078de7175635fc86891710d7e4594371818b1c2234f46eb86af07b203740e483330d321a7c3bc875d0d661b2c0dc8153046d346e6a086ae99e7) (ReplayFast.packedGroup 6 0x38e403b813508ea05321d9cdef1ba6167c6fb433580d60c248f6866100d60c2403385f723da0e7c300866704fa447c035830900fa47b4920806702d6035c070839f0d2201641d980ad0d161da434e85c904fa01ac88f830923da01f4033816b01ae49041cf8691042a0cd21d9c6010bee0e7c25085ff0af201e471d8d471c72468423a8846866b37bc90e8d37066a01e48d9427d8026019c13e866500c60a4458d8d6500fa45040b580c101c20eca332c06b0dcd143e06083b38c86143a13ec0670c860ecc03e914102d6008c070827d05220304287c0d3030d09f61d991ed0cc201ac920827d051a143c89e46618332063c696450f86c6105c03c881d00fa019c0b580e101ae47b402c80ad0d121a2c3bd87690cb61a748ad850f0b9334cc68a91af19f5143e03e806702d6038406b80590392005401d82151a310ece0358013240d0c260098d52823b496c33b8dd280d7004c27f8067223604746ae838300fa05ac018925d023a01ac1408dd6823b446c033811d03ee0a0c04f850e823b004c0338309023a0204868832987d63594018816a823b0c2488d911f002613fc03380590c0617dc194807d23da05ac04f82f7004600c406b80e10502172428d846b07d219842cf8dc91c56351c69281c9059a04d41d9811c8cc347b46ee8d35033219621f4c0591a9e378c6e88e3503320b340e483e907671a7c3ae86c1076607fa2e4c28100fa019c0b580e101ae47b400984ff00b200842e4865923a225546e48d471a4a072432782cd026a2c4c08c822b0d3e27fc3ae82a90d822d0c2dc81fe8cb301f4033816b01c2035c8f6801309fe016403c841b0b3e36e468b8d35026a0b3408c869f0eba1a3405680cb1aed1726009802100fa019c0b580e101ae47b402c8de31c860fa403b923f0d3e1d74346865901590ca600980671aca170c0328baa8613004c033830901020fac01891111ad10c2603383090a36145c1cf911b0bee180419491ed0cc10ca60098d5519da170a184c5f7223617fc1cf8579223e004c033805900420c241e7808107d600c41ae8367222235846b68d6b23360ef420f864f075221ac37d87690d1602b4062913119cd0c262fb911b0bfe0e7c2bc911f002613fc03386030c021a442e491ed013e0bdc2508281061201dc332859f234238e46a3864f0651199603e806702d6035c8f680130042353c32b8dd1059a46cc32cc0cb1b2517262fb85ff073e15e400980671ada35546b585c301aa193c2af807f050221a4060409f8c86027a2e1c01324ed170669a92571aed143e00984ff00ce35b441591e0865311d463a43098bee17fc1cf85791bc20ca418443e980b2353c694834d1ba10f8e0cc8d4f1a8e0f6e2cf8d34869b0b348e343299bc6157c6dc43099bc636e469a864f059a2cfa0a7c47519f5029e13d8db8813f01f48a0816b0046038406080d1030d01c68a3867280d7004c0338d5d1bae01f48be816a804306640ce8d4d23da35aa009c021019603346bc80130042032c04f401380e2053c0538383002600840628cf7226238442cf806b1815057e6e083830bfe17dc2bc8e0f0abe3212038c071029f008406680cb1af2008406280cb07d1029e88d8021019a019c0af8de700e30c2c010801300d22322010c02100e2029c0a7822f001207c414cc215236d053e05380710042019c2db8293068a0d2433e8659064200140a78215236a37320a7cdef083237d2053c0710042004c0a780a703e20a641858b8b171e17041ac8d9305430d445a6429980e2029c91f91f30706385c868841f07b5029e0a7807100ce029c0318b1b052219f414c8e0f082e384214cc5d100ce19f4009830b1b062e2c40c83d30182109c5b840a78532029c1508299029e008400980670c0617dc185830906b208a45a682f706a245c46c24309861247e414c430980e20a6410a91b485430a640a780710026052c0338643082e10741508e171c22145c6bf9131216214ac0c18cf7104605c44d142a180e2107420b802100260c2c18482a11b850c2611186411c7244c41328d050492282214cc0710042019c14c82910cca19f420b8dee853300846f3814f00e2004c03386030bee0c246f69163083237d48b8835905ee08a614c8228861301c40108417083a37bc1508df4829f01c4010801300ce180c2fb814f247e07c4116841f0836348c03f8d4b12aa0f6c1ac91eb21a245c417b8e1106a208a2116cde300fe352c89a41f1a2de37da0a7c0710042019c35f8dd703e247441e78419029e37820f8cb8303e1057e35f8dd280e3088403840a7842a3702038c0210026019c03880a71bee057c8b1822d2446374a116c28b0459057e0048dbb1bee17fc2fb8641073e157c2bc8c85171208440af82230b3e08ac6f78a4d226209920afcdd305163672053c07100420a4c0538665043236ea053c0670526174c1a485ff0bee0e7c2ba82d91bc901c6010801300ea01646f3819507c637dc13f80ad0d121a2c346868f0ef61da43ae87390d5a1b1c383869d0e6e1d7c0388ded22c6029c0fb8d271ba5029e0328de71bee09fc0ca801300ce36ec1a68df50652029c3278dd308d61434116851d016a10cc2ea85c90aae0ed2038c0211bce065403a805907c637dc13f80ad0d161da437d86890ef61c1c009806702be07dc6e9807106520f041848a5b1be5057e6fb8b7502bd)) (q (ReplayFast.packedGroup 6 0x37441078db6845f180c2fb82f71b7648741a782a0813f180c2fb82f706b2207411782371ae635dc6c98d2d059a027a11bc229032a01d41a880cf23f60f641ed805b015a1a343ae86e9046e167c6dc82cd054108de0ca8dd11bc60b34419422f87661e248a441f180260d640af82371b7635e40f88df71bea017411741e1800a3354009815f032e08dc0f08309800a32e2150c307160d078640e8005197e09f40ca8075019e017420d80ad0d161da437d80050a3611ac0f08cb522e24614669427d800a337211bc01306b2057c0028cdd1972476c66d83510c9e2f42118c07f0c82452c11f422f903a065403a84e50c9e2f4449481b503661434056892f0e6d08b60028cdd198232e42cf830b1c19057e009815f00fe0a3412181cd02e7065c00291c3197d057e0b980130c0617dc1ac815f034e0bdc033830b000a32fc6628cb9196a0d441668b068447190413280051982088c6624173800a33540028cbf00260d6440e815f0a2e146c28e846b02e6019c185822d0a56001465c8cd9234e0d445a98b4d07ae0f645a481e1081632d46678b4722e20ee4669422d8026065a0b9c05d0c861904132818302e6065c111c005197228d46564197800a33120b9c19500ea374c6788d7702e203241a881bd132e264435c83d9242d05ae34680ac82bf004c1ac80051982331465c91db06160a82009c01302ab001465b4013800a332c009808b800a3352009d11b223e190c30185f700260bdc04581670762060c03a8005197e32d466e8cb9197a32b402e82cd0836010c0b880c712f646541eb89788117180c2fb801305ee446c0454013a236004c0d3814f800a190c66e91db19b632e411b8cc10762060c1188cac814f0014665409f86162852045c00519820c2c0534013802601fc5cd406b9a1a022a009c5ff0bee004c035809f032a064c0cb8e111b82375c1c18d3d22e2167c2bc8e0f02be157c0aa8ba480d7053c6ae8199004201ac695414f832a064c0cb8d3d00d745c41f04013800a01ac88d809f00ce332c30185f705ee004c185814f1b92351c71d805d039203741668b13161e193c2df8e3903fe146c361846b0e721a84090414f8616180c2fb82f7014f001465f8cb5142e3372035c067223601ac04fd27523f901ae00285ff0bee32fc6658cd519ba0c2c2cf8b8b23b645c42bc8a2919a5019e0028cc08027004c13b82751b81004e0538dd6800b0014035801300ce1aba009c01300d60014033809e802701ac184800580ce0014040822c800b01ac033822300fa05ac0179175044647b40358005045e05cc00984ff2382167c8e9400580d6019c0a783210b6e0a4c1a2834906960b2c002807d00ce05ac06b914102da47b40b9827d24ae066c6c7427d9a5a06446a6417380d6019c0b9832904fa202c004427d86520cd4033806b04fa0ca60b9808100ce08b6116822282e701ac0b98067051e0d2416c834506520d6c19ac06700d6027e147809e865301ac0b9830980ce09f6147834905b2004c6ad417380d6180c2fb817304fa47b49208299a43e48141a982f284fb032c0098d5082e701ac03386030bee09f4135834506920d2c165829900fa47b48a0816b05e605b401780d706a6090c0b985c0853301ac033826b068a004c6aa826f1682356213ec06b00ce088c03e816b005e45d413e814f00d6004c27f8309045e0a641d94309844601f4033816b0046450403591dd0526143a13ec01309fe053c035822304fa0a2c14983b3045e456c2cf912284fb01f4033816b01ae00bc8a0816d23da01ac02c83450692090c1a582cb23ce170403b80ad0d0e1a2c3bc87690d661a740db81191a59088e184814f80d6004c03386030bee0a141a2834906a64804179406b8026019c0a78d5d00fa05ac01891ff0026053c9048d5d00fa019c0b580e11a3a04d406b8023005e01ac92084ff00f208646e081f71bae04742cf83830522088c0ab818d1afd055e02c81570159088e20b8b1b1c1d055e02c868b0ed21a749378118829f01ac0098067029e088c03181f7023a202c0ab818f0cc247b46a84157a1a202040098067065202040338157045a004c03380591ab234ac8b48d6d019a107c056868b0ed21bec861835d06ce35841de83a708d611d428d8d6a82af004c033805923da35648b48d6d019a107c056868b0ed21bec861803106ba0d9c6b083bd02ad088e0358223029d08b60b5803107d5088e0098067218600c48888d52829f09f40a781f700d6004c27f82210765053e035830923da1984035814f0446448c8b1422384fa447c035814f06120cd4111834d03e2106c116434da3de091403c807d00ce05ac07080d7228205b492091ed00b202b4343868b0ef21da433d869d069a0854927808719de09548ef434d80b234dc68c834d1b750cd603e806702d6038406b8031004647b432c83e8829f09f4035801309fe0cd40fb85c323da49041f185c300fa019c0b580e123da48f41cf869100b2053c32b8ddd1a8e349403b803b026a02b434387790ce601bc6d985168caf01f4033816b01ae47b491e801309fe016403c83db015a1a2c3b4869d0a3611ac8f3811a8b930d440db414f8b8601f4033816b01c2035c8f6839f0d22004c27f80590b9201e4056868b0ed21a741ed814f0b3e195c67d8d28829f016468b814f1bc10f6e1ed8d4e8b9301646ee8d471a4a) (q (ReplayFast.packedGroup 6 0x46ec34591790d9201ba388c4f308c51c3618d80868e130e5c01981f28e0f07440f9470586ca0e52381c1f50df700cc1cb46f78c1a192a37ac51f08de06e4907811a8d27046c1a186928de70d940d946ef859646ca376c25f0c951bae279864a8dd3103c04e46e7881a192a19fc0dd031619fc34091790b8204640db82cb06960cfa36ec365072d1b46069840b01391b2e1b283988d9303fc253811a8d8f0dac1b4860a8d87199429046c1821a13d40c146bf85ea04aa35cc1390a9903f618780fc85eb18c417742ed85da17f417a415780c6055a035c07300d51abe03b922c8d5b017c8e546ab88324602354c0731c091a9e02890ce8d4301945ca4333831a0cca34fc00523b51a7602881ec8c7302d431c4699800a42d2037c05900dd056603a8158846701dc119415b80ea056a1d4c05f0751021e039808687bf01e41ef43a780be0e9a1d6c05f0759057603a815c83ff01740ff412180b6048208dc05b0235047e02d811e8233016c08c43dd80f20f72044c073011108d603b82348d2f1dc439246918ee21a9a347c77d0e1900563b480148d1b1da4394468b8ed21a5a344c77924691a1e3bc87048cfb1bbc36e46778dde1b42333c6ef0d5119963a287428cc31d1439a465f8e8a1c7232dc7450e2519663b187528caf1d8c388464d8ec61c0a31ec7630e9118ee37687608bdf1bb439d45eb8dda1bd22e3c7390ebd170e3ae872a8b831d7435c45518ef615422aac77b0de5154e3b385ea802b197c00a45518cb600522a7c28b0485153606e805b225108a60c582288a87018c5bd41d78c52075a11dc07f0475143e02890d4814301ec050409d80f60272286c60f0a9d081603182048413018c104420780c6081a105c0630415090e03f8242847b01fc11e423f80fe08fa120c07f0481118e308846282530184094412f80c204ba098c0610261026e03d809a813301ec04c412d80c204b2095c06102551416307854c89ff183c2aa44698c1e1542233c60f0aa51196308846888c3184423243eb8c2211821f4c61108cd0f8e306863a87b7183431e416580fa05920b1c07d02c505a603e8168876b01941da40c9879e03221dbc07f0dd500860ca8020876700148bf43b18c4e43e21c1c36d21890836031820c869f001466d434d800a336219bc00519a50cd60028cce8653001465f4307800a32f2182c00519690a860028cb085330014656423785260302117c145037108b60309124845301d406d816f02b107c62d9826283c3141c28291e5067106ce03283b6829f193431a40c98026180c2fb80c923da0a62064c2230192004c1428353068a06a40028cbf23b6053c00291b9042632f20a7c005197247f43218183195a05c44e240c98192004c1428353068a06a48ec91a500f2053c0b383b1225a09140028cb71972476c65e8cad01ba010c0b880c7010e056c33d87790d55053e00281e08193004c1428353068a06a48ec8d2b0d92053c0648bcd061a2e2a0a7c01323b20a141a98345035234ac3648d2d0c860ec40c18ce502e2264418689828193446c1ed40138026088a056c07301920934021808680270014665800519aa053c0d981f7023a0d64009807923da001466291a7196a32e402d819906a207c465880d9026608b40d18cdb083202b4343868b0ef21da4359869d037e046408d82cb09fa08a2116c00523da32d402d8079228205b40db86b70d721da43ae869d0d1a046c056846b0832146c66d41f1800a3304662864123d232b41328249060a28020d9c01323da180c2fb82f7029e0d6417d414f814e004c0a581b3022a053c0fb81f083670b2c0a7828303ee018c00991ed000a335465c8cb5198201e40c7805b04ee446c66e841b0b3e03541168cdb0c9e08bc90982bb17c609142ea85c70eb61d7c3b087690e721bb434e868f0d9e02b411981b3001e0462117c59f083609dc00291ed196a016c65c818f00f208bc4a180ad0266031c65891e9195908b603e822c845f1a343ae86e904ee001465c818f059601f41a583370c9e336c116c1a31729088e0028cc883e3001466a81e19982167c88d8cdc829f029c00991ed0c0617dc17b814e82a3016c02e8d32829f052c08a91ed00fa001465f8cd5197232d402e827b00f2063c166911b19ba106c2cf8cc123de059c1d882810486091465e8cad005e031c021806b22220f5c0d18b370c9e336a009c01302a9030e0fb806680270014665800519aa004c061835903ee00146608cc51972088c185822d06a22c6c5a98b4d19a60f5c5a4840b168e0eec66740c3800a332c0028cd5002607dc8b4814f223606540fb8b190506018c00285ef0bfe190466e8cc11972106c2cf830b104e20840a8877b0d121be43ac80ad0186031c5ca8cad034e32d40f08cd303e217542e28557040e42cc0e58ccf0a9a32f42a18b9e83e300140fb8cc10616167c1418bad0bde17fc32082b70b1a09642a78b9e83c3106c1b181e10baa15642e241e190422ec40028bad0b7a0eb423890b90a5633620a7c0051996022c88d814e82bf01fc855401382aa004c053409f851a174a009c08b03c202fc05b801306b2057c0f881a7013e08fc1188255045e35cc6bc820f1ae108be12286030bee0bdc114881d032a01d41178351019e47ec1ec8237054234cc02d8e090b760c1c5ac42a1a3f6017470485bb041e2c7c1668d30846f) (ReplayFast.packedGroup 6 0x43e23cfc79f1062210c263882e906312c425a88308f3f1eac3cf84ad0f4d35360328061087a12726a5c0bb0c5214626a0c7911a9635046a38063043241d26a5c7911a82352c6a3806100c608647f54d4b8f2235046a3813d0f5612b43cf4d4780ca018478a8e8b08e23c326a0c0610f22019424c8d411e2a018474587a702763ac26a0c79100c2019424c87a700da20ba69ec13d0f4d34ee77a813b1cfd1e4669687909a6b34cc69a8e6500c234de0998e7e9a6b01847538d339a6604e409f8f6e9a673e4409a8fd49a63008c00b810c9a5b02ec28b4d2b8f2e1ec622d864a8f231e441a7860d0f3b02c421686eb0f2f02c421985ab08591e463c887970046005c086821900c23a2c75881331ce11e5e03180610046005c76a8feb026a04347d947958f2a41c42ac90788f2b15742ad909e8f23128c05d87ab0f721e44587879507c618a428c879706421e723cbd089065e1e5a3cec6c321e1195636186548f231ee43d5863709461e443ce82f90f2a18843d887878ca21b0e36187868f63019403185b70aee1ebc2df87b09a53005c01285af0b6607d239ec73d21c1349e67f83989a4b1c5c2294d23880e192a68ec7af1a3733fc3d64d199d46085c7524d178432088480a4d159cc608647d54791862a1e42683c7af0f3e0e943d34d05842a084481f4d018b6213fa67fc06500c633ee29a857499ef10dc87e8cf38a421cf6390873c999716ac3754ba186be0ee41d3470b821a041c2e3c4f507d517160ea820487bf0f7c2e285c70e151b3e0c980dd024118ee0298396854b05ec088429d80f2167c0e4829d04661b3c8cb863b17420a942e2429d853e0a7466585c499e30c5453d4425884a0302677c183101633b6070911099d7196439949b599d633b443f80f9136933b607a80fb121933ae455896b01ee2ae22f1c43d0c62182a2f0c5010bc217942f185a10e9e19422f0c5010bc2339a514c50d0a0a01545144ce78a02139a672c5b3012e0992050c04f01411f96764905d077a417a3ebd04f20c2167c83347d38fa61f943eb486581e2113a42cc62707c52136432884d0a062162432c4fd0a0e219266ec4d707b51f4e18887d28aa7154c32f844c99b716a43254cd99f223df40b88f248fa70c3c3e94c9780f601fc1568c96998301ec03e8cc08fcb0c6c3f24cd581e20612669c08507ae3d4a667c4ed09a625ea665c5c7241533267c581711e39331605c80b701020d240094cc189e2060a3dec6c10f7932b61eb84e68f8312f487647bd995a1ef43e04cad862632b265fc62521d532f621b84ab089d32e633e871e8d8301ec014801900fa1b040bf4cb78c92060a65ac019005607b2658c81504cd325e2d68264991b099c3c2c019005607ca3bbc777191a3e4c0ba8f488cd719ac3c24777992e4002337c2d10cde1dda3dec30f0f790f6e31483da995b0c743f24c979efe05dc79d4c8d82de05c47934c8782ea3d3a334c669074d321614481d3040d318e9258a410231302e1418bd083b707640ed860a97c7197439f852297a3072c103443181aa10c21d6c41b06c6157c1d64bcd80f210643444bb5850208f23bfc77f0ed52eb60308bac976714c42a247b78f6e0e9a5d6c06509310f7627283dc975701440864159832603740ac4ba5850a0aca5cfc07f051603025cdd0b11e592e5614782048d2b0f1c225869500dd2e2e06c80dd1e311a5634a80fe829b016c0a64b8980aa00d25c2c53b170718bc3054b7b84da071c123823296eb107c2ac83a88cc3067c07381308bc319843c387330cb216ec2d085e10ca12d6612e82bd81a2027215ac2bd016a0ad25a9c4f71687025c0c34b418b2e16345784b3f850a0d2259bc73706b52cd621b84a5089d2c7e332878696371c643c24b1989da192a589c4ed07d52c3e31583e2822303840b1410b8222006c0854b078c1a43e452dc5f70c950e76302850487270e4c00f839c949f17fc3254a4d81a6027251ac04f080228a61b38394942f43e42fc850c942b10dc38b844c9413183c32549ff87160fa24e2c6310941265e31882f0932310f4230498d8e3211321b4c6050a1a141402a8369072925ee21e846292f30e2c23345a38b76168a4aac7170a0624be39f852090d714e401a486980ea01e4275843921e61cc242bc76d0c69214e08283e890a314e429b803487570aa41d5481f855a0d623fcc7f9061e207a427c6570e6520ce03c80771065211e21480c0906714c42d244eb887213aa416c28b23e120ae00d81ec904f0d948624823809e026a19cc30b0671208602881f28df3467c37c481d80b611d435590cb024120660bb8086902b183c0f9480b89e2061a3e4c03f077a0ea43dbc07100dd1e6e3cd9087078e420a3cdc3bd078242122e7c5db0b9d1e260cf80e702c51e062d984148efb02d42e8471d810e1c740dc477b833e04a20ccc199059a04623bcc365092a43123b8c5b30acf14b432545618ac2159c305472589161c923b4c4f30ecf1844325476389ea192a3b0c37106de182a331c07704ee198a3afc6c707291ba612e86e88ebb0d9424590c48eb701840d280c08eb348c4044475380a22eca3a4c1a702511d161a191428e870a1c159473b8bba192a39cc27923191cde14281a9172908de0d482368e6b0d7c1d3472b80aa0e52394c1a500c208da392c12b0062431238ed19f0d691c4e345867e8d93)))) (q (q (ReplayFast.packedGroup 6 0x39a47668e8308ea157410b8ee70bb634c42b98d8f108a13544334d5d89c61384425c4f3087a0fa213acdb910be019413a8eab10930eec75442759b8236e442f86eb0aee01946e6852d10923bfc032833704ea177672a829d9bae192a13ac065066e064406380450c9602f40328057004a09d42ee85ad0bb23574774823d1e1e3c241378edd0842156c14e4275817a02c40328057004a10bc1f685b307fa08f47848edd083209d40358249056e3ba2424c6eb10be36e429685771b82147403280631ba2375426c84d31b8e157423a8845109615cc2ca85d91091375e058840f1b5f36bc2174dd590be36e469883bb1cd1374e03280630c5a15d26e4c26f1b9137462bb883f1b723734325483f89f602ec0328061004e008c30085f7060a430c88884a108ea1a7c41f4dcd8046005c308810d195d372613a8ed89b8f01846e1c3bb1d0537066dc885f00ca018c76783bb1d9936e61e48db89b77008c00b87b1021936e6032885f0786018c10c906c9b0b160c2ca858f0f5e1ecc3d68d298b52288e29a850490bf1bac2bb8d2910be0f0c0138017072a117405880611cb211d4216898709b2166c425485f8dd6008c00b8a2305423612424c85f09a621226dbc06500c218142fc84a09a531bac6db852d00ca0cdc6944db780ca0cdc058842d1b0b101c6944d478446192a694cd71175b217432546eb8dd6009c0118017175a13bc27884ed072a34a40878d468cdb19b42264d298046005c08780651a5239ac1e38fc09a530f041dc8e68975b1bac2bb84fb175a02c421684071a521e7c6a3c0651cde3f1c1de8fc29a531bac0588d8508591bae69483c31a52019403186eb079641ba375c6eb1a5200140328d470f3637ac6db4d47842a34a669480631da61bac10b8eea9a5334a46b883bf1a52217469ec0651a5b0cdc3254d2980ca347e1df83c51dfd1bae0328d2d0dd6347c7358caf1cde0ee46db8e689a3f1bac6968d29077a0f0468f8db71f8534a62bb84fb175a01940308f711f8e11bc69e46eb8dd615da41dc3c90796425a375cd471a5a13ec325852f0f2d15de41d83c30aee1bac41d8d29000a01942948db91c5a0f246db90969b730f2c41d4db78c9635c605884091ae210ba6cec4090c9534a603283cb2139216e2778394907715dc375885b1b3a02c40328d29085e20ec1df83c519a23bfc6b890ba907702c42178d9d0a5220ea6d9c62f05f920ee66b80651e16192c6b8883a9b5f005c5268da38b5a192a694c5770dd6216c6d18d2900ca335c66883b9199934a60328d291b5720ec7854d299a52108c6ce83bf2176019475e80631d9e02f405885b3056e369e1078ee89a53367400b80251a52205485d4da38aee1bac42d8d9d0812217485d4d9d8176019403086010bee127428d4d9b9a5a065a6c9c249049a3ad26bcc24b1db1217601380170c22183c1cc485b80ca3c341df8f148dd715dc375806510b614ac78683bb10b935ce022824900d5217642e8f049a8b35140334d478046005c308810c9a5b018c0138d2ba1863486064808a90b70f242bb86eb0a56216a430c027002e0e642d7839490bb1174698485b80ca008c00b83c3144642622bbc85b0aed210e1dd8eee8aef34ac1e185771a421e4443088430b062172421c0bb1a9a210c28c8d4690770eec78145779a421e44430883b097e15dc6968f149a5734843c8886100ca34ac6bc883b097e35cc78583c9212d35e66c9885b9a421e4443084e10b06163c42e8d7910b5364e69580bb016201946c9909d085a13cc1f5843d0a2934ae690879110c2366c41d84bf09c634aa6cdcd210f2221846c4838b0b1e216a6c9cd210f22364a6c4c0b108593496692876c8dd71bac69080651cd63f2405d83cb1f8e14ac3c888610b06163c42e885b1af21462375c3c31b121bac3c88d978c52135c87c46eb9ce20efc3754d938f56132c43046eb9cde14ac73782a10dd536267388d890f221e7c2708e6e9b13018472c8e5d1ad614ac7374d6b827611c43d34d218a3a15dc3c88d6b1b26348473786eb816210b43cb8caf0dd534866c9851d1ad61e442bb80651b1233443cb8d211e15364e28e87910176019403084a3098a12b442585170931219e2db806500c615642b9859b10cd363e1dd8f069a371ed431a85830c261ebc2c78d1a9b1315dc6c44d8d8a6a14326c4c797016210b46b587911b12138c30887b09b13361432583bf19ad3616011801709e613dc0874d838c0a17e424e4d4d8c5a3532695c0651a5a42722bbc5771ad602c403283c307960f246958e2d212e10b43cb8d229a5735ac3c8806522b2386c69584e29a431ec427146eb8dd6138a2bbc3c31ad602c40328d21085a1e5c1e48d231f8115ce2bb85f90ae5347e01380170c22183c1cc8d1e9aff417410a907e8e2705dc3894d7d9afa40140ba8f4c9afb05dc0b78f3e93ff10f427989fe9af318b467f4d778c2a19426b9c79109c535c601380170b5616a41cb4d5d804e35726b5c0bb0a2e0d3a6b4cd611cba39140b88e5a9ac3358472481751d1d35860bb816f1c8d1c4e044871301fd35762d583e49ab716a42824d59855a0d6a69ac0611a69203e187880e8df31be40444d538c560be41f14d5181f2114a6a7c4711fb51f261af87c89a9740dc10d90549a83083c1088eea90633f847608139202520be7f4813920351e466a08d4b0f22) (ReplayFast.packedGroup 6 0x9d66b88dc683fb0c1432541198c22183427140178bba005a02bc4f307d1005e08c8275029e005c0998848802f046402b814f04ea07f419f801709c61e4423c84fb1b6d005e07880bb0162008c00b843d07d213d4279878b02c6026c6b044799ba61e5c3d785050af61eb219fc33f09c107f608c8057029e07f43da84d70f4e14ac23a847787763c120fecd850233015c0fe814f04ea142c08c8d71026a11dc22c8309175911de0138017073211dc29a8cff1ba618dc26f447780c611dc2ae8ea288ef20f407c87f68233015c0a7811908ee136426a833f867e1e4223bc1fd00ae046431b850b06ee128c0a7806500c2009c00b83990f4a33fc68384d70f561e4427d84a1086a113438b873f0a4d046601380170f6a04641cc847719fe160c3d744778232015c42e84e310c211dc52d41198f6a142c02b84a308f21eac68d81190ee9142e02b827501e204cc285851d0bde138427187b50c2627fc33f46138a1614746c445ef8a16147413a813310ba015c0a78027002e1e4441f84750f4e13541ca88611a45142e13a813300ae07f40a78027002e1eac285863709ae13646938d068a1709d409987ab031a0ddc02b84a301b2053c01380170f6a11e41cc84df0f4a11ac08d86a30bde184c3d18635083a191c28546138c26185c67f87ae8f47015c13a81330f6a128c0a7806500c618d43b590a50f7219442db85730ab21eba23cc479071619fe2c787ac88f3015c251814f04ea03c40328063004e005c1ca898709b219fc68387b508ea11e42b985b70f721e6e87f86508e2707b4233466d8a5a2822323c4390cd9015e2ee8056874705dc0b78f4082331994293405780ae0efc0a7405784ea03640a787131d5e063402b83a30742105c3d787a702363c446a6869b21621e948cf8f0306f2011c3d1870107fe395a02bc71304ea03c47578cd700c63b4c1a6814f0162015c1dd8f032162191c7888e5706c604640bb83ed0f16202c216471384ea04cc75741fd84ea03c469a81fc8cff333c3d341fd8bba053c42185dd00c63b24663822301621e6c203871308661cec10b8ee28233010403980d9031a1c04063867f0cf645e400a868903fa0462389c79b07da09d42ee8223198e191c729804100c239fc06c8ea70e260634380846b0cfe45e408d479b84ea03c40588027002e10b41ca8ccf0e2701842ee8e7f029e3a9c6b587a71dea11d42958ef68c8f35c4058840b085a11dc32545dd8786053a19fc4750f4d06660cd84750235053e0a7819900ca018c10c9018853b112407f4199833206340a7806100ca018c10c8fe68333053c13a813f019600ec05d80b100ca008c14e842d0f2e0fb42ee879b0c8e34f427b840702c635f41e480bd017601940308f651fea403438080d9067e19fc84991790331191e078806500c2183c323885d1a86386c67e818701b205dc389837d0f951e6e0588797085a0194205840d1a7a1dce1e48e1a8bbb02c4216814f00ca09d403185dd1eb6102c1e4906c8bbb018403280631fce03646e280b1085a0fb43cb813f019600ec19b81770e021c4c33f8681089245e436485c1066641bc0dc846b09b61e4427e864b09ee1f122bbc21120810a760a782750ee61adc2ee8577027e032c01d8065066e018c030879b1fce371406c86c9053a41ba3cdc577027e019419b80f10162085410887b3053a1e2c3cd84f11b5d1e6e05e80b100ca2d4c211840b056e1e6a14ec52d05391ece0328017004a20546d445dd829e09d409f80f1101617743c547738a3a053c13a813f019606e42eec0bb02da008c03282750aee058c6be457782de05b405d80b10046005c04d84ef02c6019419b8d630539053e032833704ea01846688e8501b2053c2bb8f0b1d5604cc0c6811b22f21adc3b9852d0f66031c2ee47b38a5a147403280611d0a06340998cd1066e06e40bb85dc8ee701940308e8504ea053c755818d01b204cc08d869b00ca3aac058842d0ee61ecc02080471caa102c77f47b387da467c03280611d0a03640318ecf00ae1c0472a840b1dfe0ffc3d98f091dba0d843cf47b38162005c04c806300ca3b3c3d982531b4e3af2380c1770e011ece058801704aa02623b9c3ed233e01940308e851d5603640318ecf01e202f402b802502da2d4c3b98e5508160ffc77f8f09008e0d843cf823d1db91e7e03b81c90aa11dce0208701818e0222349c63105ed15de2bb80650176008c38081631d3115de2bb8449004e005c032844b1dfe0e5427b886100ca3344696457780ca018474281370aee395466883370162005c349809b013216cc373470180ca018474281371d5605bc3c5469380ca01847428137094603c43d287a709ea25ea2bbc06500c23a1406c87011d32064c34985768e0302ec01191108aef01040ba80fe88ef009c00b84ed10b5053e2bb806500c23a1413a80f11d5604cc3cf852b1e1a11dc032852b1e1a128c778814f0f6a18dc26c870108461ecc2bf858b1a391c063d28065004e005c3d1839506f23bfa0a7c06500c636142c183770f5e0f342b987010c9a16dc3dc90a50ee6053c329479f80ca01847428f0b08de12cc2538f0d0f6a1e9429490f90bf6118a3cec5050dd718141f4457788d601943cf8f0b09ba334419b879c84eb01942bb86eb10be36e413a87971b9a21147358065066e36ea422c0b10866019403180610776)) (q (ReplayFast.packedGroup 6 0x375c40084af122602c46294dd79bba376c6eb4ddd989e316c2598bee9bb712a425f8bfc9bb343142b94dd7982a129c6364dd595fa2ac41eb8ada95070f5c5414dd395fe140456b492fa44e13f44974dd19ba2227c2588a969ba3131c25688a49b9b373456e84fd15a1373628185011585371e2cb859b154512be26484af098a23a26e1cdc3096e132c5fe4dc391da12cc48b491b8a72077247ec91b07ae23f26e0d0c3082936ee06984329b7316dc4224db781fe1f6c0dc4cdb8c1e336a6d7c38b1ac917861eb85e09b3713f449790a09b1f16a437b4d898bf6115487c4d85887a13541f54d6d840235ae86285749acf16bc8564d6586ce0f92430c43d10c1358e34b87309ac3012c04c4a1d862a28726abc5ab0ded35562db85de98d71404635486189aa21826a6c5cb0ae6352e14185de95232a445474d438c5e14f43054d318a0e14046364d079a6227c2634c50718d133f6316860a9517015402883e88e2716a4389474f9a0e1d3c30e4961951627ca4a6c94d19fa25824a6c315063a25324abc31d12ad2a26544831713e1287e18a8a1e90af01541cc461d8b7e18743284765857e1d9442b4a4b8636292a50fc31b143d2a4618b89f695072a0c18b89ea94432a4418a831b14412a464fc8317152134f621183e69a6b140c3284d31863e25b2696c31f12d521ae27f850d071e21aa332c6650a061482693c62f05e5347626e90f89a3718a487c4d1381f221e2545c3171515253618d894c92c3252418b89608e2700cc00f87129a0f14cc2df85a099ff03541594cfd863233f24abc31b12ad287618d8a1c99fb0c7c4f1471386ea0d9c3894cef872a119a673c04d01353356069809a997b3e247cf81711e651f0e18e87c2996303ec434492b836206b449547b78f6e0c746894c878626258a42dc5890b1e2a8a424c85b1091206e40d899298d7140c62f4c2d985a1f42429c4f3071a214a616c315061e2d1a5aac30f16a92ece01890c28de302fc3784bafa2223352327c34f04fa193c053492f8cba24ba542ca73061a2a125d6c30f16f92e8e1878b56969b0c541878b4c971f0c3c5c74a6b94e20c34541498d975644440c249878296060a4c2c2bf059125f622180348f9b03e43e649698606367a4a7c6210656194a46cc031003e043244ec4ef0ded219e189896690c318a424b474b8cbe1d2a42fd0c310bb0dd41b38504889f17a4227485b863a0c544cd484992e60c6454748458a6a21122dec61d0b7a1942422c6270add210e08b90e88ffb12f43fe483f8872339a41ec4450c151cb621c84eb0e5a113241dc50718d520de2228125138920d600f81f28fd70c3c5d7477f8efe18d22d3c5330b7e169a3ecc7eb0fb120960f58466903b0c744c247e9802e1fa23efc4b90976307a3eac7df0fa9206e0d788d890330a342ef480d81c2043a400c4b90976129460147fd897212944744751886e26343a847f78fee0c7418789848fef29cc3f6c31312d11fae18e91988fbf0c5418e830f12f91f7653a831312d51f563ea8319061a257a3ecca79062625ba3eac961062629aa3e8ca7f0f970c3453647c5897612f445947b792c60c4c53643df88360f7a3dac4f119dd1c76063871c8deb064437a4663832a198a3cfc645196108be065822e8ef7066c40e433984ee0ce23abc05d0f3d1d561e1883a8bc316ec2f045e38c22178a380c04110311abe13b86ae8d5b09e435646ab80be1aaa354c0390d511bbe0d185168dd3068c0b1465b80821c0231cc0e70ef5157e06986e8817b034431c406180ea01e46b390d11aca01dc6ab81f71aaa343c6b685ff0bee157a013c1690062450486181a10025008e01280bd0486008c05d911122d20184182815501ba019419b80272186022c20b8d9b00c60ca4137883f069e146c23581930026469c377834882cb068c0b245a5851a03022afc55f0af21fe22d1c485104d0fce18a830f1019093e12783f3061e20921f9c30f06360fcc2d887d487e70c3c2d1807900e601dc3ab85a50eaa196c1f947578a62206a33bc1cb0409168e2d185b10b5e19da2d1c5a3106a16cc18d87dc8b4716342d187570b560c6c3ef47578b4619de18d87d88b4716b42d9883687eb03e465e424f87ea200412787b5053e1f421fac07900e616ac2d487fd0fda1fd441987550cb61edc1fa424f80e601dc2d188010b5a16a43e887fd0fea20cc3ab867703ca093a3dcc5fb21f1168e3fe87b50b461f423dbc37b0fd5168e03c807300ee168c3ab87550cee196c12781e50fea16bc1f987ec8b4701e403b85a3100d1ed62d885ad0fea163440047b38506082a006c02f003607ca000c94f000200343db47af839608223d6c6070ae91eae0d485168f4f0c3c186889c8f4b0dfc5d947a3863a0c7c4fb43a38746321c803479789da118a2dcc797185216e461647978b7a16ec61147918c5e14d42b7478b8b2e1604613467f8b32165c60f464780da251a30bc1a30221184e30586c70bdf14f401a45dd95e20c3c5d145779a9608542bb450b81ce44ba13ac2751292079c4ab427583c607944b541fd89e2368a0a7c0df05ae04a2058c4ab096212dc62d4017829e005c05883c300c20efc74440b1829e0f0c13a80b1085a005c0308275029e1e5c0fe84071b8507f60308cb303f911e627b818684eb053c1e18061002e0c140a78cb304ea159a19fc4e51d0d) (q (ReplayFast.packedGroup 6 0x13d40bd8fe907d207b41c58fe68da70c2427a81550302062c22e91bf1a52441a14ac60f0b5213d43259131002505f600485a902fa0a5427b8de1009e316a35dc2ad04c60a9e2a78358852b16a46c6834b00f617540b6860f0c9617fc0118223060e119c51a801306a6065c18491a70da606040aa8da103160c1406e87570a3a06f435a86bb22a61b540ad869f129e09140468263054e08dc6428294929f44b46a247578bee18048ac834d221e02c2369ca35002644ac7f490d7012e09046a2417d801216a4307804d02fa13c472487570612088c69486d302f605540c582ff175600bc0f682ad032e0d648df833b0ba508ce2cf823282fb01340be875709ee0e540198fe703d91d5e4a786d082fb16a43078d290eae05f432586010bee138c5d5834d0062037c0588feba18e12723abc0090da613dc7f38f648da7342c026834b0b521754307864b066a088c03382a1008e3fac0f68245012e0ab41f381970026022c1368cf506c20ca40c091a722560a9c06b87570da53fae0c08fe9806600bc8958f7da186004a1b9c37307c93d960268a4c9e930d241ac4b4585e60bbc0d2812a962f02cc28d46bf8846293235ec28f040d00267f4804d00122c5c2d481ed0a721412356cbb706462d12176c6bf05d9002658b8d290b52183c12280971e923d942788e490bfe119c1f2825504b23df4045801300ce065c13e8341001209b4863859f05960ca419b81c90d5a1af41194fe9962e37827a4c5a9162e14dc2824c658b0a28b2337c6150cde43da58bc04f00f616a43078c651b1a3fa427886d1011a07a412c86ed129e177c01183890b9600d406081031e91253e51a860f012e1bb486b801322563862329c61521ee1dac852865306420bdc4a78b169fd33d943684b1d8c5e3dbc3054b1196222c727f3c08d0859370e1938b08977718d43b6871717762fca58bc6150c6a1db43b58717214a194c58b8bbba436166c5dd494f8c2a18d43b590a5129d36be2c28c289a0b36bc75c8d05206912be2578dc296f32adc1878b789fb703ac3054fc3816a02cc1a24a598b3629627e0c4f719b53e7e318883c98cb31943684a598b0e29627c9c30f13c53dbe1618f6e8da3013c3684f8985ae182a7bfc48d0906182a505c30f14153df67a9864a9e8302d42e94ee3911a20026d7cf411dc531966328daf14693dbe16280349ddb3ba423a8e7c9dab3bb482c82211da93bb610b82191dd93d6e148820698cb183c2d48c6504b23d6c7b2c08d012e10b27adce490bbe3d4e8838012897712ec47384c917dd12ee26184bb11d9384630a8e108f3718543cd4f4f9c923d36181822298cb3194707c4f50b52183c5abc3031a8d2c765ab832f1639319602780970b52316e1ca85370a192f262818c6490032f244008e0f18b53d260b081809e83086c1078ec89e7f18fc79dc62b05f5388e84082211de937ee3188445058a182a4a7c653129e1942692c4f5214600d4081846297972db41878aa4977318d46928bf28d271eac28b8513034e1a4a3e2cbb9062a1f124a7c94f064e2c342808b0a975b2eb45604bb997722f0c5e584b917b12ee65dc84bf09762ef2490c8a70a0e229248bce231242141c48b47fd8ffa37ea48fc92909fa247a771d0511a0a3b8a5d1c2c70d8d000602f80009697014c0864a8f951e0c541868a7c951f2e8c5474b1796960cbc58b4b1186560c9c5884f11824e271277fc4f10ded3b9e07180e50c15395672a905104323b8a3c0c4f70f013b3618182ee9d0f44440bf4b77861e2dda73fc08d0305395e060808d0f69395610b82211d913926278864a98a7314c72484c10956300a446ce55097e130c4464e55944a132c4474907897e132c48343fd87fa192a729c62d0ae1314e6298913096a2fe2724c8f7094e24723a4c49d0e92125a723c30305e539067208b00868f0a141a34e438c5e15c270ec37f1c85219617d83e288fb10dc31281171c3a11f40a5872303021c5c4324e4386fa2faa720c58b154938ee302843f1ad538e6316860b0bdf14ec2f74e37870a0fa271ac62d0c251dfe30a877e8d0f1a1c33d47658c361d9270ec625022e38742744e3194a20c6c56f432581020c922a9c37d0aa538be26a897a9497292c56a4e2b83ca079c4fc4e2989ee355a712c4b117c72f8c8504d8589ea36122ddc5bb0ca1388e2808503122938766b1847c99d733ac2d04e1b87ae0fc250ec4d50761258650e89609433286418d8a809c3306040c18e17809604322e2c2910b893856282805503d937ee6fd8bed0962239a700ce0117fa12ac4764e11a14e18d2707c4c717f138362608a9a9c0f03ac096473d8e7a1482702cd632141380e221860a9c03129c26089169bf712b4263890692ab12e44aa90da9bef0f8c31f862909b937d600e802f021937ce877921a9bdf1cc438c921a9bdb10ec27e90e09bd7015488583949bd30de486d47c181f21f026f3c2910409379629a84689bc716a46c64de18b5213fa3b7c76f0c69213e42783f09bbf03e447b4ddd803a00cc1ca4b838c1e14d45c14bf38b0a2fca5e4cbc910012a4625d84bf098623b250fca1f15212fce2cd8bf29bb701440c24dd789ee16bc00f8093071e37025e4c4bd098230525dccbb917911f163e28aa515ce12e456047c59bae1f142628a949baf2a6c25f8ab6977313145dc4801926623dc25c89128163) (ReplayFast.packedGroup 6 0x2ee473141f580aa00d41c481f48d0b03643424ba380620e5a3edc03300622e8a342c18d026605dc02087db037d17ae2f58684939b16c42824995939a22040da89949d5f22a4452850311692f6e4d589a50a02268a144c1d305120812073c0e71d5d267610f8e6091c742145ed88e3035e2672842d08513a606b449a5085836a06c444350838b5a098a840c0df025941fe148820aa0fb069409743f58e2e0fd2291c4fd0a4507d602a81f4a0f318a426a90f8a0df14d46f18d29222601546b5906d840207b282cc53b075e15d281fd0a307d51426284816a942b111424e466b89522852249c6210cd643c2247c493091e076a5d7c03b01b605bc065815b175e01ba5d0c41d174140f620b8363074d406e06d818b02b508be28f8191045d405607386e88d2b00ec34a500181a60ffc04d8ff5803e0f927b6c13f02723db27f5c1391fc13f0630f866b23e93e4e21b847a901f16dc3cd47e9819606dc8de806e802f1fa400b880e9ec7181c2fc82f29e9f16b415685de942b43dc50a876c9e9b0a34729c1db04850ce60ca83389c4704cc7114781812e1e024bcc5af12f11c060638700943f16c450f4e35a1a2004a364c1370d91388e0c682949c1f014c86b81089c07435c5a54def8a5e13b4278810a89d3054c2744de180a60e526edc50121e136ce027805302fd36ae05f85d09a8f01ec04084149a6f1d546d54d33824a3faa642c12505e5320684e83c31e2931967b78f9e98b70b743054c018522177a5f2c537071214125e4c12301dd2eee62d84fe977304fc0998e7c975f454c33a45698ad2182a5a4c1a906892a2631785748043110488840098042383c0044a8387ca004a50fc53903d2143250cc5cb0485002601083030012088c7e0400980420c0c2d4860f0012351a012c187030603845d54009804a00242788a1f03d216a450c8a81855e10b250fc5a9143d29666988bc919011ab63568be4944f0c3c54c4a2187ce004a50fc68f0a72288250cc26512c3342c121483f8c62380a347c26704d20aa412143179bde20fa012c68f1a5228642d48d8d00aa0c5c010860f0eae07b46a2802500563d3c50f8f4d12c212ba50cc68f1a5216a46c68317004237ac3e2c4230f8928062c28c0093d734cc7538d371cc9258621e8e348fb71f6c07f4653832e378414c43178c1e16a418b80211e9d0c5e18b8f9287e3431c28b84a0864f0e2421f83e8862f194c010868f1a520ddc1c58a1f07e20c5c87b876b214a4054193830f220227b428089ea87e343dc3b683f114011a3e0108a1f00422964616831b0b062a221f8c3f112c2286418d8a8287e31a3c513868f061e0fc45404a2787e22d2241ec62d1079194e3298021143d28862d48a268e27020464246538042288472980210b52183c3898d291b1a14d48008387071e1d5c6a281ed004a00ac0e58baf1bb216dc32984db1ad636cc71146539c220c8400983770c5a38d42ba84910ca52ebe80083f91a511c4e2d48ff500121c4c30a8baf082a0ddc0108a590c2a0c5c5dd4baf9fea00242d4882b175e13fc28287570a7244446ed81ec975f0ddc86b8baf1771296652c8c649ebf3d7c83e8f630496410a7c9c02114413d7e7c98247049a3d7a7c9cf55049240f24a7c1970026253c1834a019f26280280ac31513c10ace05780b9056540361f285371451394e010898d1fea183c38980130e7537667298dd8a00f45740c150018b52401a7fac4f509e213dc80085a91fea401e6948deb1b19400627884f70da93fd62168f419e82177a771cf4108593abe0cf812a9c2b01542824ba5817e44da4c6cfc3174908fe7a08742804300242d4802109e2060c0c3898d23ba207a010c34b001216a42ea860f047e13d43258e15048a0ab40be914f04ca07a400981f70486343c5d983cf21a21bc48c3826b04fa44440cb80a70766145c20f8061238a00847044e158b5213d44c647138e26430a6f0d12d22e609240334cef929e065a4c6c60f0c9617fc0118de108cd08fe00485a90c1e08fc677864b1bc20ab48a7826500261bc45d9898c9bc3060c0c38fe90d39351630381cf1c2933be11f80090b5233bc15681e9054e0992685c0b5085933be11f8757175608fc3ab84f7001205fc888882b816610b23abc02f105508fe00485a90c1e05f43ab864b09c60d3414c83071dc60934125819700ce0aac11f40238046060c0c3807d1fd203848ee8053002632161b38034971b0f9429b836708cd282e18d8a0a8eaf1d5c2d48d8d1e8228d627b842c944f00740198cee8eaf13dc2d485df0dab035421646d395b60c3c5c646bb817a3e6c73781391ee9002e0058688852b036408d417d855a09a205ec0ab1d1204fc7ec40ab826604d47574009801216a4307817d09ea192c2ff82951b1a119c4bc804f07ce004c05e830706a6065c4a782630d760a2c7f491e3234a46fc85980aa817b356405e809c852b002430785a902fa13d432586d3052a1b54004860f0b5213d432583090a3a342c03385ff0bee18041a5816d06a633d40cb832922ca469c0e4875702f6368417f91a505960cec8df81bd0d6e472451381fe8eaf16a41f48ccf071235ac88385de8dab01346ac835b03da072c8988d208da7002430785a902fa13d4325816d04460a541a981970612469c36a815503021b4c6d0834d060a0b3c3d580dd0dea0d3a36ac04d0c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c00945b5999e13b4269858380a60faa1ead0d9086e439a114c43b195903ce1ea80f30451133e2d784fe891f13d41f443d582ee08a21d6c17702de3cda19fc28d04850cc6279846485c7136487c42dd85ba05d40b78f4a85bb3cf40bb900284af095c795423b84763c7a14bcf2f1f0a05c47cd425b9f0205c47ca42579f2e05c47c1423b9ef605c47c642299e8e05bc79c40f382ea3ffa032c0f300c908960f181e515e107d60fa8a6503c627f20fac1e703ca277a079c5850b22165c64e406580ca328c2c08c9e80cb15f42c68ca4807b164c6514015807a01ba001c4ed0c22005422e80f300060b3c0e8864b03ea010c1128353043a0192112c01508ba03cc00184ed059e1844853835883eb152c0fa835904b607ba0fac54b03a2014c1a981f50449089e14985d0844b152c204870283eb102404185ad04ae16d20e8cd3b028a04e47f841658eae041a032c065028a04e47f7406580ca39f2021c043028a3faa032c13b1dd5010e760813b1ced000e00a81650006010c03241798416081c17081d4815b00bc083406589da1174308864b069a0efc19b404380060594858834b0a3a05e406381c10d6a467c35b918901e60054276845d0a5e184432090a706b206a41ad8d710812115c0298065085216a42ec85ad173e0e5c019802d0062211c147851b08d607d4056804302b700e404340438106010c7af4065881210bc05a81a9162e0d2416e849c80870efc1e58d931dd1000e276801508ba14bc04188270a22000c676818280071844001800506ca005486690b300a6031c0bc834b0a3a070435a919f007202241f683970a6a056a001c179000633043c7400389da005422e852f104e144423590b306ca43340b2834b0a3a05e406381c10d6a467c35b868d22f203cc22b80830c2211246768183044a133c00180d701c6010c0c6811a80870c1430585350b1e21fa001c0830306209c1b290cd00ca014c063803500860634001404386ca01940298035104e4334182848f03a239dc8538042800711ac08d800301ba021c855848f03a23a4c1258e90844b3a2474e818d037b037408d416582f2005404184ed08ba14bc43c81830346401a0adcee7020d05660e88820820313b43b340f389da005422e80f2815b010c0808ebe8087010c0568d79010d04067598ec5075a3af2079c52f01be069c0298083222a483200ac4ed02b204040a080150a5e435435d40158a5611540ac8101018e05e402084490a3a0d2c342815b199e01cc2768611104e00547458e8513d6064402f841d037a1ad43599153233e1a2404380f31ce6091418290a7177209c41248e811cf620b416e823a81e73a2c80d90b1067d0056667882708aa05640638179008214741a5815b00e618448588015031606f435a86b322a6467c80d82290112021c0b2822500be1a240798ef309ca3bda112cf0d09ca3c220b2c3d11e26107478440f3848a1a64135822701e63b842728ede81e708f401781db05c604b200ac0c7199e039c0ac810102b60104041880b02f201cc1a5851d1d3e3a6474a8e9b0322017c1b181bd0d6e1ad4359919f179a021c135824501e600540e18225047a3a4a079c0e701ae03cc8978e9712be0cc44ba4101818e05e40ac8041089214741a5810082b7112428e834b018e05640208179027e04060e086b70d6a1a2c8cf870d02010566041880b199e05e40ac815b0072059414b818b03223efc0738f86852f031c0bc8083101605640ad84ed0072059466789a10696016415080730a3a18440de86b50d66467c04480872162268c1ea8fcd214e0f447dc82970d110f5628389aa82cb0d2c1b9852b21aa05947ba8f67074305140c587e886e7063409c87e882b7056c29590d51cde396409d887882b7333c7388827134239ac23a8e5901ce396c85890db1345056606380831016333c0bc834b0a3a0564073816509b214ac0ad8fbf037a0dcc35b8e591ce2462423a89c1216239b42c186aa86e70f0c0adc0e7104e39ac7b881390b3622120accccf104e031c041880b02f201cc1a5851d216a062c0de86b70d6a1acc8a9919f02b239ac01c8089010e056c7e490b1219e3f120adc24507da01640c584ed0a5643542318fc71ee20dcc0a280dd1f8a21f41ea83d1002a1a240e1822504d608f47da41598696031c0bc851d199e42d40c581bd0d6a467c8a98083101605640ad852b21aa21ea0adce71216239b4272815b02ba000c188808682b30e841a580c702f2147466790b5031606f435a919f22a600e40438e672162056487481a521c204ac06b815aa1d3062c7bb90cf1ee5056618881589ccf333c88643a18696031c0bc851d199e42d40c581bd0d6a454c1d08e6690f739bc72c813b08e221ea733ce6701ba056c85890e10a560f0c1df8e6e9ccf0f0c72c43a180be0d2c06381790a3a333c85a818b037a1ad48a986b3104e020c405807321aa42c473390e1137a05741d0868906622722870c3c31ce2436e2728e6ca1ab333c276852b034e118c220812aa19f1394188815ca16b209c72d83c31f053efe0c8818d1eed059627681648b6b014c1cb85b500662084130423b83b608ea0b2c52f02ca118a733ce6707863efa855c02702a9429e325840921431cec84fc0d5085d426623884cca12f00e40375087816610ba5d1c01b174528461878a10a10b069c0974f6d9eda) (ReplayFast.packedGroup 6 0xea420b8b9a82af02ec722400b9c8a002c05dc2211e45002e72280cb02ae3c640d18f310842059c7938189017e02ec05b805919c2337c10f8f1d1e4a072c33b800118160b2c17082d51e56159430580ed10ae3ca49258c63001619ca520c0bf0ad62f42000c0cb031202cc05f83c308ea1074000827f04e209dc7998f231e42176c12882b682af059c7228a411e56107c5248156948339145208a498396111a520c0dd02ce39140ab841b1e5a111c1b68189017e02ec3de8e4519c2337c33b82cb18c63ca402a90b30e263dbc2b28f9f2189055e06e8075031202fc0ab41679c8a09e41398f211e46059c223c21f1e3903ae03182e90c161b1c07590a3088d07fe0ff8a490d9d265e0748fda92a305b40b148bf80ee09dc8c648718ec2431242bc6c7171120060d3812a851b0a341f280330485131612c86d08977200425d8a91099613144854815887a21ea079c0f319b1122624484810c151f168128ea7027a3f52356cb110d591e9e09e8143028a3da23cfc1270e5f18c424d454d8a9a1cbc4a880f912911cbe07a80f713cd1536447887101f62222273c43b09cd0f7e3d388bf062a226a035cd7b043e01aa1cdc05507350aa6025810e80d70aa4156806b019603146b791b919d1047e029810e80d70aa415685db00d6153408f8d6f1b0236448dc825119d21e7c6ba872f1b1618343088e9707bd1cbe2ed8d9119d23604035860d0c220ab43e283df87ca361c1f7859f17d1047e2a6806b0bb617c42f682a9055a16b42ea88570aae15c42b780630e5e183c08f90c50066007c0f98da504860f7a08fc189048a11ac4cb91b90396488440a82cb024e00dc0288d3900de19cc1a1811f1a7e492c33986750686467c08f8d090e02338a4cbc46b031236941ef82890596049c6978139023e290492543df9b6a183c30882671b3209e46888dad06c2167c60d8bf506fe0f7a42bc06b0bb6183c30682a910ae302c1038db50066431c6d485591771215e03585db05520ab442b91b904a21e7c863860f0c1a265c5dccc270b22306242bc2191b29153630786110a9a0e4a397c60f055e16b41d5872f00f632322a6c2ad0b5a102c2a6825110ad265e4cb855b0aba38ca4cbcdcf0ab237124b4c3151539215e306821f12d10a561e18ccc80d701ac156860d06060a522a6c60f0c22099c3cf8856852b37fc1e18cc680d73a742f885ed0c1a0aa415685db00d60bf46fe893921660074733406b9d3a01ac12c8e931b4a087c666406b855a2ee415487bd0d420b2c74e854d104e0e0c8628cf91c3e0a54035879e8a9b0f2c0c482cb1d3a0ab423581271a723524681811e852b0f2c15487bd0d423a7415782ad0eb6068469c8d491a060a542a68d5e80d709441e582a90bb63a74307860d0c220ab4122806b1c4e3a6c71f406b8072031402c87bd0d42062430786110836265c03583ed07263a7a4cbc5f50c1a09fc7058e13104e122c18189969d3b0f246bdc2ad177318345dc4d1187fe434a3cfc033003e1e7a14ac18906ca24e4862805500a611ac14a821f1a213526307860d0c22352474d8d3e9a7318346bd83031a7135ee3068139060635ea681c2ad048a0f2c74e8d0304b23a4c74fc21f1b493a7634d919f0c1a031401c808702da166c4244d038c1e18343088cf91a063a6e1c98e978846138a749c04f1271394600883a69c9b393410c82131d71393681a821f1d9126de44089b701f225b268ccd191ca2085c7264d19843208847ab4d179a2e346273dcd4503dd345668a8e7b042e39826efce971bbe3a4c74b8ddf1d6d3a6610382f69b870cac6e14e97843a087c1098ec69d27085c7594e91887611ea18cc319061a25fa5e0cbc1061a2d9a58dcb1b24353a165148392962f007458b4ceb803200ac6754e81887a33f2426c5d10f2121064268840874716bc740429787460a5a740c4f30716351a675c1ed1bc5139e1eb8ceb09cd39ee10c82211f5539ce2d990ac9ccf08142b84e4f8bfa181c2b74cc999923de2725cf431ff605d47c54ddf8432088410f90329b6f15747874d9382ea3d126bec5db0f21095e6be825699cb33946c98e4b048e39426c9c24904963ada3d6c5fd0f5935e60b881b89ae302dc28d4d3b88ba0e62676c0b70a2d33967278eb5049a3b62435c5af10d532b62d785048dd716b437b464f89e60e2c37589788463025c2d982ad19ca42b4118914f017e0a3428b864e941316c450448258b620e4441240d184ce034404d48b98a7207a44bc4899913222e407d88748fa7325c3e94ca581b2066c08d4ca3929615c2632cadf03ca27b2528c1e703c62942608d1470e4d2ee61818cc6962f00cc1cc407180e240f2578c3ff01a610ba4fec31511c126ee20588228fbf30443ef8bf09273183c30886ca923f26ec07c8972897f247c25f85910b2618346ef8aa4926b172c2ef44bf923e183c3068935098212fc49c4935923e183c306893515e203e449c4935923e130c30788ee923f183c3068611123e31742cd8bf0923f183430885910b262fe248bc917123e24d24bac62f05ed21ee86384a090bb41fc3d985de8fd321741f247638c221d8a3c7c48507051bee00e86fa8ecf16c4889470d8b6209a2381c5b10a191ace279838b07d51aae632803482d71904131894e819b0164066826d02d51a660e588208d1b03640c68db68d1713d481f46859efa)) (q (ReplayFast.packedGroup 6 0xbf472a4afb8bfa17d430186091ca511ee21d850708f52bd63088cca875313f41d44aed94b2323a457c18b115d19962538664845313d411449af831626ba571c61f1a691c6e3088e80819b01dc06645f189da1c6a0d9c5f1036514ee316853a8e8703543a14ad789e638da329d14f0ca52b2e0629096957b0ab48414aaf8c5a41624ddc46d174105f62d6817c8b6b10f42da45cd8bee17fc2e6857521a2089c009496181a626ea23ec4ab08f91b260e689608d1f036436441378b5a1a3a055c137015512ce2598c5295430b0c6a14a9386ca0dbc1f44a7997f6303c2818c0692df014487a48af818e35e20dec1930379056e124815a8803013c1b38401072d21be0d08b9e8deb04ec37a41b38bf2181c2ff81b28fb3041408185ee8d070a3c10541d784621a0a0a7c4d5029e075a265c5ad0ec508c611884ca87ef081c60585390a190f3608b87fa84630f3443785ad055a2a841fb8abd04620f9c3ec876300263f9c8a746558a02195239fc5ad055a2a4c0be43f7879a2b8c53c88af00da164c57683f70e7e1d0438b8691155e25bc0d780f702912abe43785ad15ae486c1bb83791ab6437c55743f7879a2b8c6e9852084630f34437861109e60fdc1188afe94f30f3457184c7115d27ce313884519f63634485c2910ced1ffe05984328ff70cbc1608fc08e37136423146e1966e0d5a1e6c3cd0997132c57d466b956a0e5a32bc4f10a5d193631f8f3b21f1132e2cc8aa087ef19ac4b7831f0c9616cc4f943cd915e2bfc1e687fb15fa29e426583f709d313b426c852e87ef25bc3fd8afd08462abc5508abd01ee0de426084530e2a1b841fb8d9715950fde4b7843709d22b5a1e6c7fb15fa108c5578aa1099613c429784a309ae13640368acb157a0de46f4871b0c9a195c1e683f7074a164c0418af515da00946f147fb8fb218cc55080090b1e2bb2335c96f004e47f453c815315ad132e5f18afd08462abc5508be9157a0de426585110cd5132e2658ad68cd72bfc3358aca89971ffc3fd8bed0756108c5578aa117d22af41bc84cb17c62bf448584fb24361c548528aff1aaa35da5f6cbe313e62a8457e858f063e2bb4004896e97d31844265852b12160d3458c44cb95422f8c57e84cb115d2f8e29583b115ea161c550490b8b5a21be43789f2920f03ec22944b78c5a1272259c4b70966241a25bc90b096e130c5f6490b91ce12a447447fd8ffa38045f7890b096a313a5e8c4f307d52f360298d3a978b14d467e4bb9893a037c3a44bb193ca0c3c5014baf80a6117486b810c973716a42864b8ba02e3f9409c8ec89577136431f44e98a0e13a20a7c43d12f60fac029839700620dac1b38365092e12740d3912f0252053c00985e294270c3c50945eb808a0e042f58088956713d40c34a9383de07cc2d6913e936f26dc51cc18323ba061a4eccb6b061e2a8a4e9c31b1471270e0c681b8936f13c43d549af827e2eba4bec4872109250e02988d9073124fe54e8a9306fe2a52487c9b7121e03dc07d88ac921f243c07a8aba9277107428f846d074e3044266469586460cbc5e240db81b61a521eec41907b924a60c1804b03012416072897c8c8f012c66a45258096026a114c4f313a6149411489050c8e0f5c64784d518cd191e27989d3135e13b449483e71936251c0d78c330c8e3ab2494c229135e135418e8ad0920b313426a8c42845326bc22d84f309da11ac2898229188e312427e8c49120a06bc55980f51f3908a62768525135e08a460783d7182e23e427e81af1c4908a629289af09da128c49d8929138608a427e8587192906ce3b081b2845310ec11487310cba1a5c39f90fd22063252494c4a308d624a448b893f087608a46b190fc927711ac29289af08b213b43248943144624a448b893b06f60ea24a1c4a31446250c2c98c92928706bc4a185931905250e1eb84fd17c514964e989af09da128c64c8c8b195213544a18c77035e13f4292873f0cba489c0a98bb093a726bc2cd831d154d27262c88c2093870c7456e49af93b226ac4d7859b13b926be27989af13920f5c27689d3094613546cd89c291c7238c8124b8994b2326a5bac4f31aad015e1c680568a7714ec1d7856e957f16cc1344ab58062007c08349b9937203dc07c8970937326e407a8abe92cf259c4d980f51569259e07b80f912cd2c464ed80f516012a46630850318fd296e0d1911094930ab41aa484f8b5a16cc21743a987ae213c114406380c60ea23e2c0d5086507460e887c4948310f4359466f865e0b0408b84b70cdd252e2f68a5a90af0c4453946ff806a428c1c2848e8d73034c04c456d8c0e17e417740bb87fe3fd452640019c8a02ec06a80008753072c42b4001875200047914447885e15b485e40018f7a39140008219088d1a8e0958129090612347c4456d885e13bc219456987862dd22b1c1911799111e4a58f1e8753088472242e18aca15b430541218242432c81e42798ac615a2119c0cb028a01ba0b3c2790465055e23590c48003391400082191e3d001e1fc90d2800339140008f17017e3c9422382df0ced000672280071c8a02fc10f8f1d1e4a19dc16f82d91e2e000478d400b89da0fa2003c1391e35000672280cb1e4e062405f800b1e66055c10f8f1d0cee302c52082cb0aae3cac1e180011e62068c78c8b8b0d72318c35190c91e521bfc33c806f000e) (q (ReplayFast.packedGroup 6 0x24fc319815f0bb20cc42118d5c8bb3057c49f856b0c2218bc5b284ed199e0fa430086050c1210fc4388d6b0ade08042ec8bff0ec607725b2c56b127e2d9460ecbff003a1cfc069842c96cb057c5b28c1d03b92d960af863309c210f424781dc82bf15ac49f86330f7a2d942798423071a0e142058ce90e7e07bc0af8cdf08f2118c2708cbf1995057e29e815e999733a401a812516b132fe0138af496cb15ac49f86fb16ca32fc415851696cb1bec49f856b16ca32fe5ff86d1101607725b2c6fb0ad624fc65f8bff03de2d9427a81dc96cb25ec5b284af209a087c78a4cbf927e1bec2b5845917fe1b440c381dc97ff0ab47a78a1917fd07762c8895682bf0804645815f03b9327e308860b0c86118a647cd210ca531262c180349887184466f8b1c97ff16b45a34bfda17e1aec48b4bf580260b641114b3781ea06b47c8456b8ad62cda5b2c9c90b36216a5a3c263188609924e4c59b139125a60358ba48acb18142b284a08ad716442cd8968896f15ac25b81270a2d2c9e308858304462c722c1c58308c51f7e319859b0b221f7a239c61508e52c8632485de958316d4269839715811246302849115112c564b783e8944f06a4060493f8c6600f2390c5cd0ae118662838619214a1c846bb855908f51f3618787cd170d23a61008a888eff0cf406047658c920faa36fc4431a111a36099868c8cdf066c5e542d189da0b42264c4d315810b46269852e8337066c69a8313193e066e0cd82d10cde132446084c91a4919be6658b6285a348a487b876b214a19bc1688b148cdf2c8c30a8b2108e714043b742d1865e332c6ed8a26833730b40cd8d43245211cc16884a305fe1a52239c32f16290b4687b876b0dbe186c3bf84fb0cae134c49f82c105a22c9c33788f311d2227c29884730ec919be3378c48964f23bc3378bfe927f23045af8cbf057e29b20cdcc2d03361f4c9148b15127e128c25986570a2210a468182371e9e0c44446493f8846323c87b876d0e2e0c3c49f921b15312c562c88b6490b729e4280850717f91b8604b84f70305124e08b85070925066e0cd830f10b62a7234accc10dc2195a191c323162a0c8c34a8b4686472fd41918dc3164d09060ed82409a932e8c00b4c198b0a30626a1ca5f1a770c3c5844d35990e25fa5acc0ef00ae00d209ec04f16b1010e0218d35202604f47e84d3983c6079454e4d3580863a82696c8c11a4b0c3c44f4d13881e192a5b6d12b06b1280e1878a028fb71f6c1cb458981ce06020cdc58916d904860cd80d9024134460d09087081e32da607c0fb1a2520fe607899e802f005c41f45a5802e1692355c0170d5525be00b896e982b005c60a47d9802e1f62437c01710dd1b8600b86e0920b005c48245ef802e17ba684c0171c71340e00b90e499fb005c6e546ff802e1bfa58ec0171639214600b88508d17005c3454713802e1c4a67cc0171a49109600b842499d3005c7b74ce3802e395a435c01710d5184e00b8612973f005c5cf43ab802e0eaa11bc017046d1cde00b873699c3005c87140c1802e030201ac0170069337e00b90a299b326a418e8aa481f703ec07b889e931f0dfc47243198632263c18e8a7e99ab2a7c18e89a699970c3c54d4cc985b641f2501c31b140532e62d986f6995332a4188830f13c932a6501831b14d9321e1878c86993f25fc18e8a6c8b132d942c48b6a993316cc04b8266908f005c4234c9396ba323e1878a94945728ac5b24c1f96ca0c3c54e4c0f86262d725fccbf91c3a307a601cc0f180532361c28bd0991708047214c7f81be04aa4cbc997025531de65c898498d30d7c1c041c1a09a3c54108907483773eac73182111f45028e0e080a30375319e1a4835498cb08447f14c6385c613642fd879698b716c43b14c53822e3f6255fc097157d313e22e8b4a985f086c769495792ae34b44f7495992b20c744fa4c27985e327c2c98c26985f161c2be8c1e8b8b181c2fe86030c1215d42e28e4e94570c44515479d8b5e0e2c279879c983b13d42324ad38a72072c2864a5194a23192562ccc91c9605dc0b78f34940f37345628ad28cff0c3c503403d807a164433f859b183900f6627803d185d313e2c6867e989b0e641ca85af1b1931261878a96824311d40904c4789da119241fd0a307d11b961af86e48d5720fc35546e580be107c8c54339832a0ce418586e522a60572411cd65002510462088822988701340f94c2186260c3c4b94ae988ba042a2d2c07f0b492b1657485071589306e6348c92980b140427e8c0492b70c7418d91d6910726e444180fb1161254e18e89528f471e8c4c5831112b530567b78c5a982306941ab8ba4981f11ac2578c15096223da601c4af123a300c2638c6c980f1acc3028978897b301c25e8e0d156d301e44f88a90972228a25ec4c7097a2a5243dc1690f1203b4018887a97f7068c8a04bf59b862dba5f7c97f01ea23025f6c96104d12fa6288879e827704ec72c4be385260d125dfc031003e043a5d0c12501dd2cde2c8859b177d2c468638d8295ff1adc8bc81bc92cf259c48480fb114d24c657f893111352bfe07a80f714dd2b0621e8b12923f2bfc48f80f701ea2b0257fc913110a03ec45949459622251242dc85b1c8124c6498898101f221da498c0fb01ea231213bc27b04ee413a46fc93111be06c444149a590f2263c0da89a495fb) (ReplayFast.packedGroup 6 0x141430285ff0bf22c52176c435020d06ae16b875e813f018c198863302be002421182ed0b5210a40d585df0632339c04f826486332fb427f41ab80c60cc4319815f0012108c17681ab17e615b42d48a1f0c320da430787bd0756403469090bb0ace1e7c1da84a90632383c25b830309f512a65f9859b095228022b6c15f0b52356425b84c30ada207a176c15f0b52287c694853505da0d943c88a190bb2057c69483651af91a2e64780128c33081c7ad8d4a8bb32584132444d816a026a21ac6311a650e764ca81ad036224b2176c5a91ab61cac28640eb83422f8a031c0630c660b940af40a199ce0992031c0eb0356018c319815f001216a41768435073a113416d881f0bb218143c480a10ea6152423040a18c2a057c27f82f10142049406f84af0c6a0a5c2cd876b1342269c30c89a2889b057c2d484b70c1e0b3c34586050c0e17e429c8491095e15b4226468b82be16a416787bd17ca356c286839119d2178c257856d0d76207c0b245d98b52356c28683911a8a1d5c0838497105604aa24bc631087a327a21ac2ed02be16a407584b70356018c31980090f7a12ec1ce856d02161aec40f8435105604ac00d8757177510d60938d0285db057c2d480eb0356018c319860f0946138c2708be50c620e7421a856d05da049c09284970a92208c351449782be16a43de850510a207ac19842ed8f7a0bb46ad805519d2125c17b42ed8b52181c176456d86420d4c6aa8e10886b16a430784ff0a1a1164527439d9ab20cc2178c7bd09fe14341c8885085d7181c34541218f7a10d2031c063095e0bc4075863302be00242d481210606057c1ce82ea89f73bd47de813f204912de2c2859b11e10486075815f0b520bc403184af0c1e048425b85a9095e133c2828539036634dc27d881f03d913ee0f58ca8873b0e2c1ce86b2896f0d3469144978b522b4c7ad8f4f03d9113617b81791eb60aac2ef42ed8a720bdc7ad8c0b0bbd018e17880eb0c66057c004806305d910d601a8851070e356a176c63302be290425d830305d7042c7de8585121d018e31982f102be290425d863101d600242d4860f0356042c03190f70eda1c5c09082eb024e049416b86bd069a0bb41bb85490c161e2421a844d092e102c14b44978b36267a176c5a90a0a181429b87bd218e338424b85df09f6203a175c6310b52183c3de84911ab60e1c1c78ce9096e0baa090c7bd06760cf4213406382be29042d48633097618c430787bd1ab2048409381250d7a35141a6856d00c61d1c176456d8b521af43de85050a7217642b687478676109a35ec7bd09fe0e1c43541218c621244090868b9a8a1432178c63302be16a4271838b0a0a17fc2d4876882430bcc09082f0863334dc18c45d98d7a136e6058354896f2b4c17b44918a6e2c42175cce9006a1aac222802701dd0b96004859b063106ae2cd8dae82432b4c35e40eb8c66057c2d487bd0c5e34a46f1853500aa0b9427084af01d62f946b58201069a310a075c2e50c66057c2d480091a52378c07584af09c206ac02a85350c5e0b2c742839506d2435c1b28109069a33ec3c88b830b6e0b5417488e3211a424477a8fbd1fe21e6c1e1812081d70b94319815f035634a46f180550a6a18bc004860f0f7a0e2c1c384db016235ac6748201006a0d342898ee7170603ac0768bfd20623f3c807816f0b362692172c63302be06ac6948de300aa14d42d4860f0f7a0b9425b8be5087a2c743428fc308590b960d58d291bc601543de838b070e33a427184bb069a14d4317860f0f7a2e0c6fd80630922391a0d5cd291bc6015429a862f0aae16a416587bd035617641728be51ad6080462180350a263594342808b01ae0d3c86282eb066e1dec18242e58bb234a46f180550c5e16a41ca836909b602c41b28cfb069a2e0c17282d5149235122eccd290716136c058834d0a77101c66d41ab9a52378c02a85350b52183c3de81ab096e2f9421e8b1d0d0a0cf4670876f01a6194a25bc62f072a0da42718aaf0a760ebc25b8496835734a41c584e309760d343de8d291bc601541c38ce90c1e14d43178dfb0d56018c64586930b9606ac213c4270181163e186831514e90b4e00d809c82bf057c0ee4231887a128210fcc1b18f907762c8859b1831057e3a3893f0c5e15ac10f815f0f7a1844276842308521764118833d03ba1f641ac85db0e7615bc8698012846310a43de80c119c20cec1ac421f82be24fc2b58633046216ac213876f05a61f7c271834d0b1e042c0f784f70c96335c10f8db085a715ac49f82310b56109c3b7833d0c5e057c3de82d30fb20d643b185db002643442b742d3846224fc2b585ab084e1dbc19e815f156a3df457a4231905624fc2b589c9183a08c4345893f0ad630740af87bd0c2210f43d287d9020a2934670835906b60b4c3298b8518291e9649f856b183a0772345c93f0ad630740af863309c212bc34588d9072632a48628d368d1724fc2b5862f1392057c3de81dd0fb204143d2856f19161b7434547a58b6e3844670832106b106ae093833d0b561e7c22290af02d206aa3b7c7bd19c224d4060415f82be1d1e4e486150b22166c4778a9d0f9a2fc22ecc7bd1e9e172c060858f867a207a118c7df046232a42c785d88463185487b876f0eda282c528874704622adc56f87a51555176652585011c610cc62cd8ca882bf)))) (q (q (ReplayFast.packedGroup 6 0x96c0004905806a241406f849a91c33db47c78ea5026a3f4a0dac93311c206d44e848e191c224cc4cd4a0f98562fac1eb8c0c8edf07dc3b741b183622212506c46312f617ec71d4a0194023be41e1909294030f241dd8efa931f239c4c788ee93f73a9c4fd902093cf156c2ac906885730a1c15c461b8c36279a068c0d104c50dee1bd8c5d06f20df4625437b86f60df461b4933835e06b45ec41b1926606c447049fb877a408a45ec4ad117927d605f80b30571236e1ce88da93e3489464149efa3621eac250461b8c36322427e8c7493cf186c64a49e394b22e2457684fd18f51d863b0849c939f01b447f49c981660d223b5c30913720d640cb876b237d26e60c5818d02aa47b41824749a1a22ecc3a449a788ba383a4d2c73b0855221e19788868ce319c46b4482f9062084441747559a6e1d5468f49a384ae35a41de82dd0002268c0b88f808dbf20f436f803493473e541de8f96912f397c1078e60911b223451f84c1112d0e66018839893430a3c0bc499989ea13dc1c946a190561a82338cac5042208ea26dc67109b5264e02a8396895f12bc60144c797a20e8c66f44af895e131a4acc9590ab615748474959a0be156483348b991723b3c2ac8ed692932af449fc33f1e9d24d62a18b9506b124ae4958d411d820854821492ba0ae30bc81c491180a60e6247dc4070ebd23d61c18d209173156c6db485ba06a3d64125904e859b42247f982cd20c91dae149876a8d73216c53c8c05182d193e01d8039000106fe06581be8b3f167c1dd864e8b3f3b6c783859f1e01193e7848f0f0b3e3b72263c64f098e12b448e464f926612d46364553871610aa298c5310aa50ade1ad8357167e0a1415b432790a233a42f140178c9e0e8c1c584f30b5e0c9c6e0804d002e22e435c48e3970a17bc58e4281957e32641408e528bcb1794228488380fe01ec1334879861a4862435c5350e3521360d6879e907704140818850855f16b405a82af15f6098a411c31d04e9206e11184ca901f079c0f289e28fbf220c4dc89108f9b03ec60789628f4b198484081808f3f26640da89ce8efb1df4495881b17a5124629a84908acb17e42b241dd83ba309a23dc61f08f5056e062815a8f371b5c43540238c86008a36bc5370dad1e4621f8ad68d1f09a41db8266829f18a40a743f780761a3a0a1c28307ed036e0a180da8f17421c097477d932621fc0da89ca820316b4080477b803e02540298dc08edf0cfc2b9476d86fa0dec47d47658c161b1c22b8de08cff19fc4f3831114dd19fe18d867e8d931b245aa8a8c8d930c34678458f8b1e2d441878a86857b096415e45c5825a4204220879685cb0b944a4831112bd149e0d78526843f31ac10f40a18b5a028455e43ad8bea171211dc23b075a364c7fe461b9522140441d44b7896e0c4418789de896f27ec18d8a5c889f1d9453a831113dd0cc605a80b30692340a172c31f062627820cdc19b05ca12da0afc30f16cd03b6076815e8337166c616844f0662166c03186330336186c2d886c88c37113c198859b00c618cc0cd85350b2e16c4381861b1b8e0c3c5b18b6916d62d6c5b785e116c11b26308863309da192c17f82228c370ab436485858b0a10b22b5c5b30ed1027e04f856a8b2f14d4254456b93ea0c4453d444f85ca166c3b6856b05ca0cc46e3859b00c6165c29a870303be2c9430d844f11e91db62cb8bf68ed736ac1a445918da2202a229c95908a60c7c4b842e58b2215ac31982e48b2316441984767904e15ca329c6530d0916466ac8063174d15ae2c88633007a018c31982ff1ab215aa3b2c30f063628322c8c59b0b2228aa3a3c0df10011cae1c48cf88e4314d43de8be50a0a35ac10082028a2b069c28a46d7870e32b2084cee702111af60268051030d18d629a8cfb06ca35aa2c2c0d304c90a5e21e860f0f7a14d45508dfb052d130e14882f6886b111421a4297852e080e1c48202852f14d46f285050ece0a5a254c38b1959114e18d8958889f03e4261844e82bf27c41888a7681db0c6c1878a0e813f0c6c508406380c612dc0af806308a6027c2c284a90b6203b41d544a982be14d431787bd17ca14146b5838b040212a4101458589da057c30787bd0c6210f426985b5096e1acc589853507122c746b28013164e0b64390445380c612dc2cd859700c6057c22985b11546166c2cb80630b09185618d8a3c8bb30c6c44a458597ee23d46188a31098603e430a81e3089d114e031859b0b2e2a8c0af853500c6166c2cb8bf711ea30c426180f90c2a114a227c6350eda1c5c36b844f0591114e31a876d0e2e14141bb84528adb0d5c39b852e813f018c04f84b688d311a427f86050ec913ee05f82b781660ada25bc59b0c661e2c2c28c2489530f945fa43ab8a6a18bc3de850d1bca19041c883891ada310a14bc60f0f7a14143208649162903b688980ec840714d41c88c4281db14d43178d6b218a080c426409f82be018c319809f0a6a1c0c0f585b10a0a287c317860f0f7a1ffc215840b080e0e2c1c38ce9006a42e427184bb069a1aac58e8ee7132e21c40768bfd03021aec14b8c8110f1027e0af8063085616bc6c68535195a01540f68c8b0efa10ca031c15f00c6027c19884230b5213b41788633001210a404d860f17ca0eac181822302010eae156864b229e3df2178c01b07220bc45f2860f0f7a) (ReplayFast.packedGroup 6 0xd740b6845d145a413c13b830b02ba2dfc272906106da417c15187e50cd10576185807503c20c2c03a815d06721ac42844a2d847a094c12a8d0485eb012c03d86070bfa1d1c5c580df1b7a36fc3cf899705ce0b0c17a846b0916416c152810d06ba417c151900b08ba01d43f283a7231222fc8c6904f04fe0cfc83349f79b7a36fc3254747a02e1d1c76449b7a01647b47f2499f989e41724b1c38320c11d160bb87451c4523d676483c320bd237e374900a91b7313c3f24747971604fc24387471f591f3676480d5044241423cfd0171d922e2c09f822d1f591d6e5698de68e73183c6b347138c563472378c79f11bd0e761ce88da85eb33a417a46bd8aee1a1e2ff85b10e06141432fc40b07f217960098c8f19ea088a2ebc9b9061117362d8860f012e39cc2ff80230a0916e63789110876f0edc5d445718a8a197c2f244a59636376a1eec4f102fa1af439f43b7861e2be2191d0a1139210ba012c00d0d7a009454981f2804b00940f740fb8646258c07d8a9486471f344cf80f511cd05060a0892a8533140c3618ae284fb0d841f783dd0d0e0222115c42d03fa421a112c4ab094a22a2056c01d015907e603b873883ef08dc03d89b6832b1af40f64115822a08940f389f6823b13ec1ac4115844a2952016c031005a00cc0028115023a175447a832900ba0654009808b1a420d04519854f225601e40cb834b1b9205ac889824503ee0a4c11b875b069e45b48d384191c1107de32085de832b007c0188033079e07da08ec11d022a007c0188033032a348406481f78e260ecc1dd8334832b04740cb82170651047600f8031006607dc2a18b95040a019c0cb811d014e004c05f8291235a0f3c389911107ce09f41d9833502aa0fb402f841f15e206546b98298822b00cc08a89d90bfe17dc0fc85cd04fa15c42dc41f98a8608140cb82910bae09f208ac223006623d4194811503f22a5a08ac03311ea0ca42ff85f7156e24f41db8d210192029c03390d107660c8c18585750aba0ab408a822b14592ade10b8196953f44c434f48f58c82150c600820483f317fc2fb81f9042e2abc2ba88f5032d2a5e58481fb16cd2a1e283829e908b14d43138d6b0cee0a4486288449437288c2d189f2932b18bc29a86d70b2e32b41c78d6b20da313214fca97061e2d7a14dc29b17be0a7c50d41eb83d607a401a484d85f618ac181437586ea088410b8ece86eb3ba410c905486cf0d9c110821920a50d9e77282171d9509e61f2836706ea356a0afc15f153d05e6148817904f20b541d6480f901e2a1c0f18a1a873b26541ce81af17a91e7e3cf81af109a2f5a51dc48b025927c651d81e3157126ce02a804f0d1d1e9e0d28c7e85773bdc2728e94843f0aec10f8c708d772c541dd83c91d5515de3078ac487fb0d3c23a830484bf3d9412f90ba87f7069c4cb41998686451c23a841d1ca2066215dc21f13e1083e1fd83fc82832adc0a082bb041e26cc2388e7885773af42388e76828315dc10d82151a9d04ee05f82ba81571aec3d3813b0156050473a413b8f4e04ec72e4ab7956e11c47ee8c651cf90aee05982ba8e2304b4703801b00621c4258ad02907863aa257dc0d5109d2bd614487b304c10e6600d839895db41ac10c8efc95af1ee42304ac58b5e42a255bc9b320812a964708d151a2e088410b81331cf126a60d781ad177921065e189a911ee2cdc55244cf8716133a151d05f083a4192040c0b70a36020403e834f0d3e210214dc29b05451aae67480350d56009c50545398b6214e40f484669557140487790ec94df18c453740998132006c026879a94170b145054aa38c5e41ba125c24b20f5148628085208b7b140c29041b383661bcc28245218a422c7c2de4a9d8a0a143402a86aa95273fa470c4a9199de0c1a1c3c387071e33a2524c62f14912a36081818694f707940f3888894f32ad45494a6f858a321252ecab50f211c46388839708c1262e6108a7d063a262a509ca1313ee0c4453e4a138636284a20ac383104e1052068c1db01a129660b792269493349c06f8b44941711145d049e980fe01ec13249cb817e174a4c7d13906ad2626376896e906b16ac86f46ed806620d2012c6ed0049142e6d0850b030125961878988921b0bfc524424384861a3a228c37f08a121fe455831d10fd24064e5831d15bd23be480890d06f223ba3b6c76d131d0c7e4f4831f12c919ae23185830cd60faa42bca0b10ad131e1c584c6886b00c421a456d887e3232242d0d100261eac32181a90a3612141428b4906a61ef42b64a4f8f222d6218cc5b10631028615680a0852f18b414b439d86960e72498c16d1261259e0b6896694970c3c5b849c9816a27241ac417383ee05ca523c01d12690d5617f8354948316c44bd42438096090a41dc6051076123a193c39107120c9a51fc01306a6088a445c30f0636222a4bdc60f149e1432176c43d12f6160c17649ed971a004a176cab505d92096004842a8e572094395485790ae27b2439c89b062621ca51ec2891bbd256e0f18cd285cb256c1724a318c62182c24e8a2b85b6004a121c0d10a4a02d41214a11924e0f5c48149d1a18e1d524d9c5771b4e3b3a4d8cbc717c20f5c5e7499b870e133a499c7b306b10af602682bc86f70dec4d8843b136510e683e881e86f710e421b89bc810b291c0428c4085bb0dec5fc425b85ba)) (q (ReplayFast.packedGroup 6 0x37c83286e9051a402a041c04500720054084882719ba047c22b808308461acc01e408380a61f346df822f0db901160228f59002a2582022c36501be3f94070900b0326035c01c906300e6055c08d90c90cf23b241e58aca807300540848dbd1b7e0114041803920ba014c22e8365023e1b2c6f080e309de16bc20a90c70a6a20f201cc0cd02123b240418f590072031428e80730a5a14ac80b90650322056c83081712016097c0df834b002a36f46df81110342416c1a890510e7627d212fc0c500e60bd20b8c17104f9056e0228109002a0e0c269810a819b1f340848dbd1b7e213c2b340838f9a042400a8dbd1b7e35843b88524808b011482e801512c23d6422e8053021214ac832901700e6269c40683f9201641840b884e510f9011608490170a5641940c88ec901960a8c82f805f0a3a01cc1de803f00de19cc33c91bb228e06642e087351fca06fc23587a70f42416c8c6832d11f1005600a905d008a3d6480b817b2016062c084816d0a3a01cc76480cb05ea06e200ac0451eb2405c0bd900b0316012c0b681090f9a102c19c8ec920be14740398dbd1b7e032c0dc86b70b8246ec0419035002a086c1e0905120c6157c2b340838da2102c6de8dbf098a095412f9051209e0a8c06640458106402c80b8ec9008a4174029810909e21f346de8dbf02b6418c22e856708120e4c117ccdb085d056e03e80c502da147403987cd06660ce482f83c1159619d433c919f0b8206e4117818f20ca416c4378737209e056c8284339904e337436e8009085d0cce01c80c51b7a36fc1f68409011242ec34090650b8208ba041c083021213c44c34325a1624182022c045018a3b22022c109008a3f940b6851d00e63b2480b89c305eb0b9c35b4045808a418c084816d0a3a01cc06f91d520ca3b2480b819103721adc8dd82f5159501160228ec90617402c084851d00e60f1c56586790b820a364579016808b01147f280df033e4442022c04502da042428e8073051a11c482f901713861ad48cf832501110a3608484a30d2a01140b6830b0dfa1a04146808920be0c961f683ef21a64182185c16d0212147403985c11386405a146c35f0772011428e8073074e40f4054841f20c2419c80b89c30e3a1ad4122919f0e86022482883ed04920a3482742a9959603143ac41e181be0aa2084c1091bee0782177c07324950b9e8dd924a83c3078408484e283c3418c08484bb07b6418c08487fc83b323f448a415d90024192084c1091b7e05740ec905f054a36f46df8bd10bf6182421e887083b305742b6906303b241745e8843d03c1076680b815d20c61124039840b07f23d64830836305ce3b241e0822b127611ac0ec422b878208aa173c3f920c2405c0ae906308923f9417383c11d910b9e238836300e624ec81e90650dfa145c86481a3037a402a152c4090ed108ae0388aca82bb0fb4224845d20ba3b2480b83c902b90786862905f07720a7c238846d1fca076628a906482bb032c01f807300de19cc33a83430aaa31a41c0905f06ba0044862846b09160ccc7f2407380e6405a0a5c10b020e03941f541098f9a10b2039cec9027e05145c58fad20c6037c0848073091628ec52483b480e704240a290630e8e419409f8fad1716037c065905f00e6402c0a5815d0216112422e905d0fca00fc1af8107156a012c7ac817104fa17ac83083ed07c905760d2816d017e41940c880df0196313c3f281d9025a0b2c177862b09be402c832845b030605b40d2905b017e06440658059053e057451681cd1a0a094c60841d98fca417482d900b0546417c02c8dbd1b7e11ac241848d03b23d64729830a829701cc0a290630e8e042409f8fad1716037c6de8dbf0f3e04ac31884831efe052c7ac807b009621444c48e4c8297402c151905f20ca064406581710072037c095846b00ea01643e68c4f05ea417439a827d2312052c8304073828a418c3a382a320ca064409f8fad1716037c065819f054a3d644a880e708d6417c06f803900e6418462782f520ba40f41f786f880e701cc073846b033e037c02c87cd189e0bd482e87352312052e8c6826b064904260a290630e8e41940c8813f1f5a2e2c06f80cb00b236f46df85fd0c0e04247ac8073007208ac16582e70586313c82e82f50672417c15181e1029647b4805414ba0ca064406581710295078605f826b132e463423591890e69052e0a5905b0072419402c81e10a120576827827702b91426039823d067e0914833808704fe343219cc48b01ce402c0b8827d12c50bd606f8c4f20ba00e43f2848b070643140739061156a402c0b6827c845704247ac814520c61d1c8328191027e3eb45c580df019646c431c90811476402c235905f054605c446d81e1933e0766805905b007201cc832805904fa1cd48309189117e4634827827f1a1e419a084c6070bfa0514831874720ca064409f8fad1716037c06580590f9a36f46df804b05ea06940cf900b03c2420451d81d90136143c084897908ba21843f2866e83b30a8c82f846b00ea416c05f804b00f605b418581d9006a0d7411583a723124634138905104a608f2115c7cd1b7a36fc3f286d1081608aa185d05f00ea413c13b8663117e482c008800f23121b3435783a7048a1b443f241e1833e402c03a81a520b602fc025807b20ca064406f82cb058633a40938107021a) (q (ReplayFast.packedGroup 6 0x155c7f2803b20a2173c4ac4039814a00547d6801120ba011c003906100e600e47f28ec90082011482f87e500e1011624583c9053d0106764905d001e00547d6807320c6147c22583c711da311c473403b8f9a09c4136827320b6413c833807f0e5100e600a8fad1c463b248648679014a0044177905c8023003c00a8fad00e6004401c8fe501b20104711869b22f21e0c35b8045014a1bd44e190630a3a3b2401d80ff089237dc2714045801e00e47f28041002a3eb406c800720c210640c8807900e6020c0a6404188d611d4020403980723b241e583c320c61d7482f4041904e417a01cc041201601f401c819f1d92001c830800f002a3eb403987cd00b200ec065806f0ce6158c13580c08073003c00a8fad00e63f94764803b019601bc3398343033200e2020c00f000e418400a8fad09ca26bc76440399c46417c2358826802300547d6816d02ee25847ac400f800e418400a8fad20ca0114831800f082e417c0088ec9007608cc3398343007241743bc83651fca055c7114039a0ca01140039061001e106c833801120c600547d68ec9007608cc33c85c10cea155433986c501521f34225836107020fb41f783d307a23d644d7807b2016068c2d280c119fa413c067905102da2dec673903480230044831400f808a418c007801187963b22007c01120ce003c82d818f008a418c832800720c201e400a8fad0f9a3b2401d80cb0466021c33a867904e209dc8cf85c120a2169401c81a31eb2402c129816f01b61b4482e4039831e00547d6807302ee1c0401c81b7048a41441a587428023003c82d818f008a418c003906100f200547d6827f01463d6402080c700223b24043c059010d004600a8fad01463d640bb80c700224174007905b04fe063c022906320ca001c83080791d9201641e0918d20be0fdc3bc8fe48147004482e804520c6028c764804f0f9a0f0482f896108160ce421640a3801e416c13f818f008a418c003906100f200547d68ec900b200ec0658087a24e08ca008c00f20b609fc0c7804520c6001c83080791d9201641e380cb224e0332007c04520c641940039061002a3eb43e681a9173e413c007905d008e112c1b08ec900b20f1c06580cd0cea46ec2aa838107de3d6403d823720ce07e40c5818d136d003e764804520c60f2c06580151f5a00ec83281a90f9a2e7c0229063046619d48cf800f1eb205dc043801110b5003e33a87830ce61b1400a8fad007606a43e68b9f209e001c830807300f61b444b08237144e09140b690670fae09ac0b38235001e03f2022d065008a473447a4045808a4192041c0cb1d9101168bd91cd20be001c83080151f5a11ac243903d018a3f92003c045000e028c3c79064800f020c7ac9017002a3eb40bb800720ba011c022807301c60fb476487e50551028e80b819101063d6400a8fad018e011403987cd070611ac24581091fca1a6c3a2919f0a3a035c21640838106028a062d0cb1c45028e80b804521a6038a003c007008b0f9c0228f590107101420189f6808b418c00a8fad0082405c0638177008a4194041900b2162417422591ed1fca1a3428e86ee8107405c00a8fad02ee020a022c3cf1d92031483087cd008a10b46de8dbf041d011676490b10a3a418c00a8fad007601cc82e83c7089601bc3398679228e170c4dd8045099901c6038806e80233b2400a8fad008201cc1548acb0d520fb433986750cf2451c3c185c1021e41441228055002a3eb403980a320ce044436e905f0ad20d74008829d07350446833854921624184088905f06ca3764859411186c615a2051c0730f9a176c15c8431069614740519016821f091402a8249194e413a084c0151f5a01cc235848b194a3f92072c0e5202d001e00383f9202e038e76480151f5a032c07186790b8204240b6817720023d62084c7cd085a0396039851d0a5606e40c8906481c7032c00a8fad0076417c03983c300dd020e041906281af00547d683ed07fe196c7ac40cf80e60a1c14990510072416a041c0151f5a3b2406580db21624172022d05f08d60e0a01cc0cf0b91005601c8045002a0424041905f218a132408540398106417c0228039002a04241b78b13177d033601f82328107011482e803920c60054084851d00e60ee4041844909da0fac07280cd1fca11c484c8727068606640de88df20c90336084808309da011401c83eb01ca1324224905d06be418c1dc8073202e24ec0ae4083802a03347ac808303c23f92041c03920c6011482e83b908e20a7c01c811301061f3400a80cd1eb235842d9839f021236f46df90bb0931033601c9063008a41741dc839f002a042428e8073019a3f94238829f09321444088901701ae402a041c7cd002a14947ac839f0072418c084851d00e603347f2847101060a8c80b80d70c2e402a06bcaff115d033601c9063008a41741dc801500e63b245658673228e26ec83290150615020e01c9063008a41741dc81090a3a01cc23887350dfa170c0cd84d0808b011482f80cd06490116041845f002a011408f40cd9d9200543e6808308223d6401c9063021201cc115846d0a524192041c08320be00e48318ec9078200e4764801512c23d64041905f00a6418c0398acb0ce619e41a185c10b860334224810f01be03847f2900b08e206f2066c03920c60054084851d00e642642668fe508da) (ReplayFast.packedGroup 6 0x28604380a1116101be04388b100de16344554111810e162c458406f90e6173403740ff9aa60f7a043c08701fe000c08840a5833622ca043c0871152000c07f4087916a021c08d8dd0810f021c45580a5116641e445280c5053222b42df81d6822322d4088811f03ae229c45484bd0a02021c4558d29115a1b0c30e411f914622d408d88a906ee229c2808df28237128c0cd8d1b1165044645188a5044a3abc454889f09ba19943ba811121ee22ca088c3b119ee22b207fc0871155031607f88b5000622c431382e31242031207fc0ff0a6a189c08888b1173634a42d483b100aa18d426e885915a633d422c827903da004c504411181fe175421540ff8a6a227c45284a9195a228c1bb80ff1152255445a40ff8a6a12a445280031162229c45a8507018b14d444f88a5114618343c980c501fe22842d786d71b1a00ac4228b1d0b5e363436b88450d0e265207fc4a70c3e37a41bc871507aa42941cf8db90ca1031644f88a50c3e228c3008577114237a438a81d7214a16ea050c57f113d01fe1448a2f04c5006683e835880231fac0eb40038022108c2d480030032359408d8b9b0056047c1cf80a109d201fa050c8590c4e051467d8cf5002501fe2d48003023600642118ddd0c3202843078d650056056c08f83771b2e00440a6811100fe03141e18c2318122f9c10c80fe818b39c423a8e5880ff15741d280c51f1a398409c807e82230a7c1e18e6d1cc2157408840a18c1e108c00180191aca16a408d802b02b6377486b8d97002205940b381450c32000c00c85a9023600ac0088d970846359486b860f02b605940b38145023e0a7c1e180a103b224642ae8ed08143000c00c85a9023600ac0088d970846359486b860f02b605940b38145023e0a7c1e18ddd02ba15742ac80a102663a8a0b3c0f10c86004c895869f0302259c4de415ba1ae365c095815b034a004a0b2c11f00220ff408f8165074a057600180190b52046c0158145084637745cd815d121d059600180190b52046c01584231bba2e6c07d815d89e21bac0f6407f80fe23c447588e711e62394299855909ce1684236875082b7435c6cb812d161e18ac0d5415785ae04b20a2cd97084616a430788590762189c26c86350ebe0b54022411f8b52046c01580031736108c00c8d651b2e183c3de811f10b20ec431384d90c6a0da402290d719ea0b5400988e2823f000c008814d18c605140ab852f09e2047a0abc0031b2e16a41da83370cd9053600c801108462ebc6f741458006365c1da84230032318c7358ddd0b52186410c8fae823f03ec2c3890e8237000c30785ff0bf243e42d48566822331cc63083d7187d02867468f5b1cf101fe47588f307ae239200cc0030b52183c28285ff0bf2159c87c40038012066c21180190222046c00180f51ba9000e211819b0032283c2d4807f09da00441688be5218a14bc05080031cba2ba435d4003803201fc00885a90852108c27682f1013614bc0cd811b022206b44d8811f134e000a08fc07f0b52183c28285ff163102862d4860f000a2c6203fc19b0032108c088807f0236028408f83d700da2faa08fc06d1855028618e8ada80ff066c48f810b0846006408880111ce201fc73780ab01421e242728e5a80ff042c48f82a100fd00662d484230fd2066c008811f00320b44085891f1cd900662d484230fd2066c00c891f0966055a00cc5a908461fa40458018823f16a421187e90336004408f902f028a2f9416890c520560f0c6068a8718650516085891f1f31047e2118011033616a43f4811f027e04e40a28bcb07920f0c0a6815709da2f9429790c5212a269c7e241578216137c7e5414d85a2042c7e58fc509163dca08fc8f71282240c49388851166251c1e483c30796386c38787190d2e241c23d891305a2247208dc9d7138e0f5c4d6411194222502001c0030001043e02881648143249c62c84c1181901fe2d4866c8057385428640118022146c307842307ce06a4009810e8033183c58c40118336365c00c8011076e161c5e540118a2216a429a862d108e172c00885de8033108c1f385a90c1e01fc03d801904ce179485d401988460f9c6b88d97003216a41598ceb0172177a00cc009015e01fc050807b003200ac0f6819b10aa20e443688050f9e256c3f0410f8b5242ea07ec0fd2226431a084c687141103f686390b301f903fe1eb8fb081fb0dc423340b98172174a072c6311d99038e3078bc4819b073406640db9c56295c0f18af281af04546cf403994f600e2067c56d1891033611e8bb51031032e254838b074620ea062c55d1ed502d607b80f514c1003e0c1892901a6003a054ce291b1e0e4a052c473114d028e289834e810f164c44f408383f6001a039c3e30c7e17e431484a909b901c629a8505104e27ca037c8890622226a023cfa91f6608447384045944636344f980550e0901065118d8d13e601541b2839500771a1c29d40399126078c45540158d5a407a008c0b5050e328a003c007202d003e207884f1499001e00a801120ba001c830800f0832064403c807301063b2402c82e723190056764801120ba0f240088041007211ac05280151f5a4174023800f00e61f3403786790b8200ec82f90c506de0114072800b02da03ea022c42d0f22137201dc073002a3eb402380a500de19cc135800720c210641cf87c90332))))) (q (q (q (ReplayFast.packedGroup 6 0x22740fc8046807f076423590fb007e13bc0fc80bd1972011e023802d218902f687d81d908d600fc27781f9026a02f40ba8043111502f687d81d908d600fc27780bd03f3421429740bd807e076423583b1017904d60ec846b21f607bc3ab83b1025a02f61da8577008f0d341828471066d00fe02380bd007e04d40ec846b0ffa07e410683b104363e9c48780fb074a0ed4825421b83c615347db821b1cdd083601f804703b211ac09a87fd03f2076423590fb21f217e431387b3041a02ac842829c841b34b42c985870f8a2e6c49b41f983b211ac3fe90fb0c1a444c0f78757076216bc096834d0c9602ac696840713a1011e01f820d008e43e431385f903b211ac87d840703f232b44e8800d1a5a04b405540478b6602f401f813503b211ac2898a17008d0a760ec846b0382245c30d86b9074a01b41da8f0a837711ac21d896706f5011e87c8627008e26d42be890e808f189c0ec846b21f60a740dd81e70f66087c023429d83b211ac7d48fa7122e12ac2588b78841b02f401f813503b211ac87d8cb90a261a1c10682a1060e079c4da420d88d60034096816d869e0d342378304817b00fc5a98287026a083487d81d9007e13dc23587a502da03e45bc84b1017905b60f7846b02da1ff47d3403f826a042c106860d02d213dc46c81d908d643ec84087fd12860d3465c81751d82411c01f83bd218a412a0bac175007108360ec846b0ffa09e20b4c10b17561d5c00686871ce504d61068135015a05a42638051180d05a6106813503b211ac87d908109e61a9c0b482cf1972010c0bac1e303ea210c5d84169841a04d435381d91a5a05a401c82d3053905a63dc84f3060e18346ce8bd0826b08342798463088205a4232838b0c0232e40f781d908d643ec70386f708260b5c15c81f51f4e3f8476090091eaa04d40ba887485af0b244218286859302ac696420d89e643ec0ec846b0f4a0b2410682d31a5a045c1828cb914050b4e25a8286841b0b2487d84f303b211ac3d2820d069a0a7471481ef05a60b5c421803885af3f8408b828685a727642c68c1e8593076487d82b9053a12da15cc2b9096a22f215ccd2d09622c8a0b6c1e7089d00fe82381d908d643ec8408fe102da0d2c760803f06e6404a154c117105e3a2214ec34d0ad50a363dc85c684ff045c08981f5106109e61a68738841b1ce430086b283b30ec40ec41f183ce078c51b41bd9cbe3e9c7c58f790c9e0e820ddc1bb041a082410581bd03e2007422641d99a36076205ac899016a25dc07c895c84bf221c43a41d9853e161c564825f04f20a341d88d1b1592246413f829f03b201b418d8a4509960a72151c1e706fe0b2436c86db0c7a15c214ec29f187e24645648c5101f213041bc8e6f1c063c0a146cd1b05190a661878b80851b09e487c862715920a3418d8a44845f079c117428da1f6183487c85f71ce610ac278832285131a0c4994287861e03fa116c639045a04a4169817e83b343ec321802d069a0f943d2808b0dc6076213fce290bee43e213ccd1b04f109f687d84f1030218e405542798b0e0a7a13bc32f14d909ce0068baa84e31024215414d829a10aa136c06f063a220212fc31d137d056e87d83b1055a056c495425394f2431211ec84d05c508d60168f7c84670c7c18d8952845f078c52142158f2e311c21f8397009e2aca0ddc1bb112e086c10a8fa08457045c74142259fae3aa409a8f94841f12c439e41f98dae1bb20a5c5010f0d005e1c58017180e01440a5418b94b2148a07fcd2d01fe161c46740ff8456233407f82110c4e165c17188c3014a089446988d7041e234207fc06f031622dc07f8210831708440fc88d30456233446085a90596161c4678045063a062c43b422b8b2634b2112c5991a5908460cd88d4841f23240cd88d50a020f5c3a788cf076234a42518377062e231483c83a9118d07e62cc88c08297052c23241e185f2088a0e6d1551c6905be50f85a90006354c0b741bf89e22822087c1451bc900ee6a984cf0f3a00ec08741a5852e06920dec7af15e9055e0748156837314f447441b783362c02084c0270c863fa40ca8259200e068446e81f3021228820d6c76b06b506ae2218760834b18bc390419f97f621ea0ccc0af066106360168a82828b211436b91130b622f94022411f8b52047c6948145071201120c5c4f70b5238a441a897b0cbe356a0bbcee3164105c650f85b102df059c01dcf4f1ab20ab42d8860f0d0e00ec17f86f71ab6103430285f91e9a09920b3c93f0189057618780a48223215c542811115ca01040ae816585fe35620aec04100c62b9a0adc7af041a2af2020ca9b0082161c57040419536215c542811115ca16b442c82f902b628742c9804115bd056e54d8857150a0444572885905f216b4038859315bd0446088858d15bd04462ea811110ad05362038cb8823f378c36b8844822302943f685cd085502965b180a5173204442ca8b96822302940a6800902210296052814d02b62d8c6a9811f0b0e2e4a0adcb970b322d8a0a6cb630b262e4208fc5a91bc634a44f981df06ca051483c811e828b21146c6411f961a232c68d84a316f216a4511837714e6046e07c8c771aa1044640e8a72818b0ab42c240a594e60c545a74085810a2702050ce051bd9021e187806f913e01bc08888aa80df01bc043842b014a02844568d970189) (ReplayFast.packedGroup 6 0x10f409b82c303e62a2c3c2807b0992033c66c413780f61324161843d026e0fa412185ad085504de03d84c9033633643248883019f033c09b812f060504de09b80af1ab210aa09bc9fb1a161a82067c64900f6132416186030c6210f43088b471a16394a04ac4f30b66351c04a884b006a041c1b68780813701ec16282c3087a02544258107029a1b8203dc16705860b14067807b006a180c19386ed026e0e1421582af0996026a0adc4cb085504de0b382c3058a033c03d8035070a180c193843d0c22134c276866b03fa023421740cf82ce0b1421e80cf09a62fa466787b5020d033e0ad82c3058a04dc067842a826f05b4161813702ce07ca067c43d09e616cc06783a30f0a1a3a0adc45909aa11740ad416d858a180c3de832682cf0b0c04a8053009e26cc0ac864909aa056e0c38140812b10f42d9809500ae01443474159887a160c32484f5136626442878242829b0b1452d8f11222105060cd898a826b292c554412f855a10aa043c087042102f648f8f908053023c018801b005200bc30785490d5502be0da81b0811f2ba40478445024a0b14018801b005200bc3188a15120a10d449c80bd090a02ba05ec08f086a18c400d8125142a24e405e800d0eae152c4b0914c817b111416280310c623df4057c0e302b1023e0928031003600a40178631011e24445d18bcd142a24140578641090a3df4861854f168e253a057c01b0c2204943188a1509e60bb40188029005e241422282c505c20bdc0d480af050a377a057c1250c620b143088a15088a13cc17682e105ee02bc6ef8353068902be22282c514de088c170408f8c1e006c09282c5006200a4017863102162ba41c58a15120a124486987650e0612144a740438b6609a45a3808f173d0066057842c802f27f4037400f8762006400780170855006600c8017008616a487c8a170bf200ac6ad8ddd02de07b205ac12d08721d5a056c2190b3a40642ac901c8087006400b83930032003c00b81d908d643ec02180ad001a2eac05581d908d60ed409a40ada1f607642358017001e010c1da8d0b041602d400c87fd02b602b44e880bd1a5902d600c88d90eaa0b22021c82b025d006600c8043051902b60fa8a51007212c41544043a1f6005c0078019008643e42fc8627015a17dc27a860d0df608244d28dde815b2e6c2154043803213d402187b907d6152c583404383de010c00b80190b8e1804265800f0855010e37680171325006600c804300aa005c38480431b12006487c85f7015a118c32490fb0c4e02d400781d908d606cc0a08757025a02ac48b8d2d190212b42c3892c828343e42fb800f002e287c0b3814c815b1a9c22f854b0ded010e00c90f915ae17ec2fc90dd0d4d006605a800f03b211ac00c8043122e02b4234806f03ce21fa056cec3209a41241e38d2c808700640ec846b21f6010c2308e070155010e00c846903b211ac87d9081016a050402180ad03ce003c10f81c109622402056c0ad21f624d20a0c00f03b211ac87d8111140e12c47fc811712ba06bc8184019876243ec00c8141016a076423586f302ea05b4703871108c6192450b4175a1f6005c31f801906a60634007860d156a117c31d864b0a8e2e6c138416d801e076423590fb01560a7448b8d2d057212b449683a503f641c20a0c3b10f65006605a81d9003205040b6863f0c1a43e46c4862713420d620a0c01903b211ac41381408033076423590fb0031043625684b11a5902f613f8fe0816b02f4007c00f09da14bc08680b5001e13b40ec846b21f6171400b860d017e06a48438253031a207c1d88003214207bc1058140816b003c276801703b211ac32b80b5020a05d40c180d3013a10bc886881e82eb195c0d1810d893e076205ac00f09da005c62385f10b2218045048214801f005c0ec846b21f6183405a8cc109e2195c0fc800f1016060406981a3018210bc1d8800305560a241da80250281003e0078d2d03b211ac00b88d91bc243143aa400f816a13c487d81d908d607e400b860d04fa0b3c46c8e492142431400780e1175604345238140816b005c0ec846b0c7e43ec1a5810b016a3324330812d025e00bc00d803121ae02fc0598205013643142178359000610e490186710eaa09d407d81bc816b0ec408581d9016a243c1368cd500da12d473740b5816a042c05541358eaa34b205ac5871a59011e0858795121e39c410c8fb2807f084c4ce4017a1f60764235801709de07e40238135007e01bc16780430aee07d44218d3913c9005e0ec846b21f602d4842803f00de02ac00b84f709e6042a05ed0c121f1005e0ec803f00de044425880bd04f2005c08540bd807e04440ec846b21f602d48428047007e01bc0ec90fb017a27844ef83cd13f102f602381ef03b200fc03790fb008607d406d81e5022e1fec53a40b5808e076401f806f022212c405a827903de13dc87d846b0f4a010c0fa8117140e3fe205ac1d9007e01bc088804708d643ec05a9081021602b434e8c070962010c13a81f5035e314a05ac1d9007e01bc08884b1008e11ac87d80ab025a04bc0178757017e281c10281c0808f02f427b84f30216011c01f806f03b211ac87d80b5210a02aa05ac1d921f6042c0378111096211ac5038fcf016a06ec10740bd83b200fc0378047022212c42358cb9140e144c71e40478b66076423590fb09de)) (q (ReplayFast.packedGroup 6 0x41ca030d0870f69016e04b880a80af0c0c08580af017901462098cb7030e0384627404983360122025c00302e1012602483f30fce0c343f140498096012402b807900ee0144030806701162ecc2dc40578092003c251805700b601bc3dd80f710d21fca02dc00f0946016c3c68cb10f51016e07c8869063a1f1a02bc04b0092003c26c87c30fdd01461278efe8097012c024805100b6019402b805b00ca093c18e830f001e01d440984d5102101d6007807908d6028426e88090f7e07843b14065801e128c03c87ef09aa366c3f8405b849e003c251807500f201dc275872d0e660ddc32c805b03ae20cc40387f50b4e288c3fc405b80f201d427587310e321f0402bc30f0f3101463f9830f102d012e431804182ba0102024c803061e20a2018c33b0efd005e83c800505fe13d40188017030a025c667822302b500c602484f5002e00c43088e7f088d01262658031802e13d4002843d0062134c22e85f71cfe01244f780130dc20f9a024d0d10f0210b2018ccc50bee2ee43a48013146646c41a0849b060a055424282370f56064c0cb91bf0d29005e27a801702f600c46c28023009100c600b817b0206041403e8005087a184402580510c5a17bc111871b058e073c0ed828104ce16c43ed803080a30144018c4c90062005c08187ff22210146018801702f6001431c861108ba008c02890b309321f1406a884f2175014600b845d006205ec002863900fa0194248870d03d21caa025c00505fd00c600b8103000a015c17d881a802f005c025803100a2015e1568b6c80a3333c02587910855012e21e848f09ea38bc667804b00a220941cb4051800a005c0258051087a13d4717809115160984416835480a3333c097404b802e13d471785cd0096013e156803c809710f442980970b9a16cc8a28abe802f001427a8e2f03360c0431c89eb002d01262b58a09029d010e89f8268802b0d0400a401984a20a9a002c0190092010c04d843d000a16d402a80511516013402b848f0c92012c21582ad229a207a025c0631091001621e8611000a0064318870700850016021843d0c86006411180050d320b6434283e8800b010c21e8643000a01ec00c804f006200cc2ff86410c6215e41f0833f1042099466783e908021a4c025404f887a17fc30890c3009e134c5188222809f18c47be90c30f5620dc025c15904610016002864300860b2c21e846b073e0ebc8688f7d009613241f483eb0f564774245806122da0c141d98223069e055416c841901ba1a2c1948d2104aa37240cb91a72365012e21e80430c862a2c00c83971efa434411182d908161a2a021c43d0c22010c667804b00b6013c42583e90c862a844a4842a809f016c02580190136013c10089490079013e025805b0032026c0218ccf087a2abc027805708161cfc01e404f872e013c0be842a80b7010c667843d00b619242d6827107d1016e04d8043087a016c247813680b7010c667809b00b613d422c819b015e0c0c812884107963a9a02dc09b0c222d5a025c0190093026c0ee4043803201ec318843d0c22010c32085b30b5a178c02481d5009614fc3638094809701ec02186410b5a16cc00c843d0c222e14560842a8093377c57d80438096033c00c807b0c6210f430880490bc6016c02181d50a7e0b84061404380b601ec02485e3019e023c00c809b0c6210f43088f6305ee034406c853f0ac2010c7a7830280870064264842b0ffe1f1402140d9819e01ec02485e300b6184429e87b1162103460678631009210f430880c38f62127202dc07b0092033c31886110f6206aa024c0cf011e1324165846b060e0cd4182804900b60344019835d0d1e47a403081550d9e037434d8551038a071c061832881a310f406c80d10c62205206cc305044618c4165846b0aae034425090d100260b648ee83291a4205540e2819704de07fa068d0c30f56004a047c883003201ec318843d08ba12743978365218e0e5c04784851efa098c14587ab03521092047c43d0c22178c47187d9011d033e441801900f618c421e8611024a033c02980d90d8e0e5c01a81db1932034206cd0b102b1033e00c809b087a033c32183eb091617fc11182df15120772067c14d024a18c421e8611019e036408340cf819e090a0a6c125029a1d8c0acc223225e004a0a6d13109ea47b40c1404b803a012a09bc19b10910366279877a8097012c347401981b200642d88883026e049419384fe826f01ec06c85e3092204dc22c8a08826f340400cc07b01b2178c2a484c90a6e10f40718c5b026e27fc0a6801903d50536318819f141504de03d80d90bc61d4c248845b1411036611180d9026e004c16c8d21032e175c88391be826f1a1c1f340d9826e134c343809b00f611ac2ab83e704460b2c009808b05b60b6406483050652065c13780d922b2477429c81550a9e07fc0e4806681b3088c00982d90652022c064819704de0b6c182807905960a8406c85d7234e46cc20c8693069d04de32185ff0d0e16c403d843d0c22125c1f58d650026088c51882db05b21cbc24287ab035227a48a7864719c61cac11c81e9123503460478106819f0074068409b89aa18c487c4095899210aa03dc09500f6181c4e640958136025403d82c5058610f426a81590e16264204dc095019e01ec30184c902b5025603d82c50586025404d40cf80c6) (q (ReplayFast.packedGroup 6 0x9ec0fd8069009101962d480011aa6003c00a802905d6000c02580450076019c26a80590c6e0ac4307804d06d20194325403b8002012c2d48003008a00dc6a98d431a5a003c307811f09ba0a7c42e803b022e013435c864b0ec62bb422d8459045213fc19780b514da2fbc7bb40598b52000c0258001008a354c01b8d4305560f8c42c820b1c9a020c31480b501ee30a4609850305990116007835307c637dc2fc894b08b2141201bc5a9002a00040148d53001e012c1558003006e01141a983e310b2082c314894b218e0162022c00100960ac4001804500e610b203ac25f01fd01162d48001001e005401482eb008a00ec31b860f1efa192c03a8605010300ac04d850480eb0004001800f008a00ec2d4801500523df4714810b1aa61f4c02582b10132183c32582eb09ba019c31b8037094218e407f84071402268c12f4067a18e12047be80e2808b16a400a80010052354c0078067218e047c26a804480cf0004025860f0b52354c01b804d0c96005400786370562000c4f9885d00b213541b48065894213e4415822c80b3137422c8917017100de00080370096000c01d82b108590136111893d031900de00a85a900020bac0148d53001e012c001860f1bee13741a980370a6a27cc7be8488806f00046a985a910ba005401490c7006e012c2ed806d117100de00a80ec8003020403a85a9002a18ac87c802900962c3c17582b3016e019c8638837015e214400186d50f36013426a8bab07da08fc06c826b0c0a271416d8113006e128c31985410baa03146968bc10f2a022445c80650002016403480c2811306440ce89e7204d0006034867b0e9a02b44d4813f01120002062c08100ea16a400a862b21f200a40258b0f05d60acc05b8067218e20dc057885100061b543cd804d09aa2eac1c78ba50d76161c743839c8173034406240af809600542d480750c5643e4040802905662c3c17580b71a56183c7bf80ae80cf11ac30785350aea019c24440b78c1e0b7c0a18ad305b215947be8a9c810301d402580150b5202045518142810301d431580150b520bac0258ba501021d5c09580af931a0bda040c0750096000c38984cf0da901d62d480eb00ea03845cd40758096000c2a482fb1bee12a436a405f9e1a3fdc09c902c8097012c007864c809716a42ef800300be012c03a840708b2342c02285d280eb017c02580150b52177c00184ff1a5214143ab80fd0c0a17e44e58177025213cc040404b802a354c02584f71299017e2d4801500520bac2ef80030c1e02bc31b80b700960fb406e80b901fa039427f85050eae18142ff91070ba601d4428817904d601341b383751a32345468b805f018e196c0c7867b0186107476a40e58172183c1c583f9071e13747a98837220e272c2e988510d46130a06ec0150b520bac30789951446378c29a86d107f20e3c0f685e5091206e2025c0150b52012c5518a231bc613546f540b7815e16a417d80b701ba011402540dd800602bc17d85a9016e13742ef875b0c6e0054175860f01ba288c29a85750da20fe4345848881bb16a42ef801500520b9471490c31ea502de26a811f009600ee065803a815f16a44a583e28137190c47d404b8b52177c0018ee28053007c8898be50dae2eea00ac0290bf243e4025801500320f8c17d80030d82026c05784dd005217fc62d804a8103128426e4029810203744e680030052101c27c40298b62006401486f706821a1c0c640298102000c38980dd010216c428689cd0056287c0148121016d020606e85b10a1a273400c800317ca41e42548d8901ca252c37b90f907c6180c040802707ca117417d81eb145603ba072c9cd08b243e400c8f3e81bb16c42e6802b139a287c00186c101ba2f9483c8cf918b613d45d78513069e0a842c48917060a04cc18440dd8006006406e85cd016e000c38940b78b62273400c802b0006183c3148d1b06d228a486b87051bee0bec00a84a11e22056435140af8a6a14dc083409b8a6e287c2d881eb006a26cc27f4015943e00642d8860f002a015c05b80bf034e06a404d885f002602bc072819b0d5a0bf41028007024a14d401586de824b272c1db855b211503963078a9d01ca14d410340af800641e43148d1b1bee11fc17d80e31d31026e001851280af000c28b4015800633b42d8860700560064001860f002a015c04d82fb060633a45f28712813717f41f1800309c2026a02bc6070bfa180c1fd4015824a006418180030012015c0cd80af0029015e002819b00ad04962d88607005627342fe86030032000c6c783e305f633a41c382d5155e2a040bb4107a18e20da062d07104323c32025c7d50033012c50f8d53055a00240628019063103162d882ad04ca000c30780c50d0e1b9a082c4dd001d03de14c8ac881d71414070c5f910c9037617d8df681b333fc2ef40d1878611da067ce4903023fa40ca40c984ee2a9a024c0490dc9030e0248688817b012470440a189c20014271409b83a2021a033c557073e0b2c1d981cd1efa032419482db032e0c14137809b02aa064c0ff91bf0386072414985d11432019a04dc0eb0bae46fa04ac37f03ce0a8c2f385e90a8a1d2c22840918b621a1c4f6408f89b2003a03ecb4d14d501ee1878b6080f32e3c56e40778492093481d4075975618444b74065883a10841598ba50432299c7f690770e4a) (ReplayFast.packedGroup 6 0x1b843bd8fe903e61a3a014c07d008a00a41f6842b00520fb4022808100b1018e08b81e31ced012e000842a808b00a41f68067001e128c0228081005613c426b84d9009622ec0378909122a0afc312843706362244492853112460004504804d0359012e033800f09b200ac02585990b26315c0008c54809700a401583790096019c07c800f0946354438f830f0cce0204036814700c6045c585406380ce003c26b8b7e8097019c02284f10102003c26b87a509b200ac5318ac300da045c1828e830152166456c402980ce003c251808100c6135c26c802916562aa461a8c3b11fe03e408b83f50d4a01ec0a3402980ce003c26c804b00ce0114040807900520adc04480828053003c26c84f1197216cc04b8029005a3702044c04109e20d4c51c81ad1a25020e02084f106b213ec3da82350126157c32540798e7217340d682b706a608d2031c04500f204d427b80630e7217342d78dd712f61d5c54981ec80c701d4031404b8082019c0008045010213dc7148223046a0c8449e804b004a2a4203cc08300ce0114065800f09aa00ac03c859318fa02045c38b3312460f3462f408380ce003c26a808116562dc462288ff18760f3403c408180ce354c03e407b939e00aa03ac593005501ce2bf802a80cf066c3694063970e0c3c56a40578b3200aa025c0410b5613dc3258097055a453c053404786fa00aa022c045061e219a022c983063a29c2020c04100560f2c020804500ea32ca022c041094600ac089804500ae3332022c0410946012c30785ed0c1a18442f98393084602c425f849d008a32ba020c04100c6335a020c04100ce011c1108df0808f473402340638c22011c306806280cf011c306861100d238b4031c52b09c5011e023822100c5011e023802b00c601041e58df0808f184430780470c1a3a6c025404780c6011c029c3c90055011e6c08053008e34fc09c806680a7014c01540638bda17cc03d806319ae126c03940638096183c30686110232108c1c98ccd198e0b7403182fe80f71834308807519ae137c24584e30096183c308842300560e4c02940758082330c30686110c8a12fc65780df1c2e2eac655826919760934446802a80e7183430884b280d7078c5294069878600aa02bc3c50792335a023c60d0c22122c26f40418082183c306803d033601ac0f78115197501060238041104e015a023c6110056010430683cb0786011a02bc02b0082183430884b309be0f24710405380a61dcc668405387760a52023c4df1c59010602980470082049c3de8ce10095010602b804700a601042f685f505e60d4c4ba40678c1a021a02bc04700ae0b7c307860d00c6021c025806b03de04546b78d2f027232ea02bc0470c1e1834031805700d600f202bc60f0c1a07bc06b40478096183c03581ef0c1a015c0238d9e80af183417f405380a6015c035804a80af015c30682fd0c1e07bc6cf880f03ea0d1c06d832b1bf1015e4b4813a80a717b42fa860d00a60a141418ecc80a7012c0358cfe80971834307803c808f066c08a404580a61b2a020c60f0c1a0772015c041061e1edc0158045185a003c26b829f1a5a136491480470c1a13c47248b5d16c20784283847d16110106553802b008a010414f84d7001e1f42020c04114be03245368d2d0582124c54c4041808a00ac023887914fe29b464381e11dfd00ae01580450082078461640418082011c3b187b68083011402092291926015c03d8057009601141d88d2d094603e455540578f9600ac0228d5314fd00ae0228c2d001e128c025804700ae307c6a18a231b1a0ddc0a2907900562a9c0888a950192129454c402b808a30b40258057183e011c6c68a2303be0ddc6a18d2d001e128c08d80450096015c60f80471b1a051483c831b0a6a00ac51189f30e0a28942e6883e80af1edc0228c2d008e015c11a86f709ee01962158059833210b202bcc2d008a003c02c84d500ae079c2a0860d00ca190c012830680cb28cc0228047146a1bda02cc045185a015c696800f008e0a7c26e80590ec61ae405140598fee34ec18e811713561fec4bf4057808a30b40888a5f154e188400784a30192195454c404b82be012c2c089d880970114000857d183d012611e8aba808f1924320804713b2163460f8a091951011e02286490c821bac654404583362f2a01bc6bd037e0d6415e809080530e641c98b4b16850056187831b1409000600a85a90002354c31590f90052012c05f80d901ba272a014c0031056012a000c001000600a48608864805300042d4801500520bac307800f006e18dc50d8045009606a47be80470092192c1c7809a8097015c0004049802a000c00090b70b5200a4861800f006e011426e847f1436431c42e897d0c6e183c27f8505196a03340b490df01321eac1f8819f1396012411d82191ad1012669a8a0100ea01b42c3859f13a9011e00185a9085a1b547a04045801e0004001803b89aa144a01bc001000643041f140018002003c0258015000616a4307802905d6011402c86370076135403380370942180430280810c9500de000804b0b52000c0228d53006e08d466d40378002354c31c80370002003c01d84d500ca13dc07d810b1aa616a4001804b008a1f4c00a82b1013200a4175806713e621741558d431a5a33842e98189008e101c5ed823b1ad2095c12d8777197a)))) (q (q (ReplayFast.packedGroup 6 0x1a7a00fc04f000e00240178627003e0a946a98397075a024a00fc007005e189c171801f009101360038009005e189c3de80270099013e0038009005e189c3de8309009e0136026800f1aa6115422c83ad014603145d1404f805242c4027805500d240ac272900480ab3a3c2728eac809f3ac4034902c809b009c003802f0c4e0b8c00f842b04e21da2024c77d012e1bc200fc029000e00bc3138a1d104e0b8c3de801f004e01245ba882a8093058c00e8ba2803f001c0178a1d0c4e0b8c28990f92162209c42c845d1b12002434f801f10560bec3de8083014e02e40918a4e803f001c0178a1d0c4e0b8c28990b10d3e209c42c80090f7a00741cb80c30106024a00ec4091a9a109a004c007005e189c171838d105600746a987d50036002200ec007005e189c171838d20f210ac4138d0b00aa007410285730bb6377a004d1111b65001e0038049009a007c17f8008809b0e2c017842f01aa034c32981a5052e152c1d54049800e00f200fc0070aa600f2003c00701bd002600f80cc800f000c017838b1a1620ac6f1839100120134003821700921b5472a8197009d01262b985db0091013601787bd039619dc10183450d09012629a8a8915f90026017800912c2000c1c5882b0b52378c29a8391003239ec0f687570396001c8588217043217940d2871b009a1d9c28c81310bb63b5468c8eed010900be017808d00e6012483c80e500ea03dc0008c91194224dc1e68b9c811b015c024855301ca01d464e407381ca015c0468b3d000201ca046c04900ae354c03a808d00022f741868b9c811b10ac1c58c9c80e7039403a8b38809300bc0478048805f0394083401f9576134c22e808713d601cc083802f0036007c096862f01ad00be55d87bd09a6117404389eb044601cc0838827005e0234084809708aa13b40688423072e031c1b5812d01720ba454440d1810e27ac07380d1018e421c095408d80060e2c101878a80e7134c22e8abb010e27ac073882709da01cc0468109000603740c080bd01c23eea06bc4d308ba2aec04389eb01ce088c4138455005e035c1c880df80ea042206bc7bd006a03a4048853502120e5c04b842301a3102c079817f01ad00be01781b90259033655d8087019a3bd4034908d104e074424a82d0819b088c3de8abb010e03440768ef106ca209c85990cd199e16d421e81d1092a241485880a700523bcc31c82ba8197037c06584fd019900ae1de802a81db0efc015406d80da00aa072c587005503661dd802a81a30f2c01540bd874a00aa050c4b90055025e2c5802a80ef068408e405d8a821db2008c01100ba06da008c0bf0052050407e8025022200442f080d9168217340688096806300c403b8f5d048e3d8203bc0770495022e000805c80ff397c10c8fa080bb03f402dc01901f500c681d8f510492410200cc81f0032325c214803102c9006602e802b010e138c25d801901ca042c0368e6e803316b402e84bb09c60d3402d808700560064056899901de01b4781405d80ba001403f851301da00ac04380a1095e01b478a407f80c2017400280290202009c03f833d0a3634f434f405d822a0174080407f80260f9c52e8f7c80bb0044486802d00520ab41a585ad0baa091403f90c3032e0ca4045826f00ba0f648d385d7017904561568061121a00a451987ab085a15ac0138a9f229d034618980d08227066c5d6410983361772040c19b010102160cd8084820f066c1db40fd83362a3a07dc19b142503be0cd82dc81db066c4f140eb83361e8a072c19b123d03860cd894481bf066c69840dd833631e206cc19b1561035e0cd89da81a3066c53e40cf83362eda066c19b18f5032e0cd8c9a8193066c5be40bf83362c12057c19b13b9025e0cd89728023066c008408d8af600aa030c037099501162d58cc106ae0d6c68882850849001e19480070056166c2c383b707160e4403085a9008a0bfa030c39107160e2419480070056166c2c383b70a6a1ef421584ed011a283422b8060811b1154030c0af05fd013e2d4804d008a0bf2026c3890a6a00645cd85a91cf621ac86240458a6a06943828a8880870de40154037806e1904021817304c5010e01b8043012e0112021c6430c821a3c7f48182806f088c01b804d002644c402786430c82010c4108186809f190c12c8109030501363218245069628e41a98cf50a16175c046809704aa065c0a89165237e469c0fb834f044e17541f380bd0832022a01bc0190b9a10ac012c4f1004a006450485cd00c200dc18489b9009a09641ad8197035a46fc19d85d0809b13c45208024808b0f9c51f4025808a13c406480cb009e0be4012825d009a1bda012c4f1009e023c01280bf032e087418340bf89e2032404680bf0161013e06480cb011a330417f804f00620d62065c4f106b6088c12e805a819301141ee8060818f00bc6a440c58812016a020c041019d030e02087da804b010401240bf8082368a05cc04111c502de0208240816b010443840b18082111a057c041163902b60208e728153010472440a780822a82051c0410c25026e02081d48133010439d409380821b1a048c0410c150226498898101f2257a041c2d50f59020656780f5138101f663f812b08820fa203dc1e713e101e618d888e80cf36ec20a405b8082192a02cc04100a23922022c04109e216cc02d8e73012e) (q (ReplayFast.packedGroup 6 0xc013810b00660be4017839321ae0004096806d1cb2015c566811714d100be008800f000a009c085801909ba000c037806d1cd20044037806d001e00cc00582f90c6e0014013810b0032137400180d91cd60ed405a8157021e00ba019c011000a009c0858019001e1374001806f005b01b4732402780220064002800f09ba001c278802706b6088c04c909e804f00440038019000a003c26e800309e20be400586f700ae00ac3d2806f0066009c0168145005d00ce00880070032001400784dd000613c417c800b0dee00ac3d2806f000200be0038019000a01d40368aad158e2ae45328043045500b601380751bca2bba015c011000a003c5d78ddd005624d468a4021926a427c6ef400780ae001a00fc0110446011444e4007801600440038e290e7200b200bc0370159001e008801700ea006400389570b5e354c6c6802f1089001e00b807500321f740088d53000d005e0088019001e128c0198035003e005c35e811100520084568852101ed0086008800f094600f4010896d02a629da00bc011003e00cc03a8019001e128c5638aeb15e616f400b8110803f00cc00f803f002f13bc00b403f802200640028104803f004401a80330032003c25180010d7a2b344b88af71606044431185030052007c39186970e2e19743a0818b166900f627e8623017a33cc7c94035802200cc03a8019001e001455c86bd09b900ce00c823300de01b468380110032001400784dd0006042c05e83b51cd5005e00880050216005c65c40198022003c00c848b0906135c088806f094600140058d5300da01d402b803d000200fc01989b5035e00d4293403f8022000457980051572003c24384d7022238a41c98aad008600a42808f04807b009c57783ad01c500d600887410d2201bc00784a300da052200cc0190022354c01a80d5139100d6008800f09ae00d41ac84330022354c005800f09ae38a44158d0b069100d6008800b001e135c3e28e29085900760028df480330044037800f09ae0444002810b003200cc0d78013003900ce008807500ae25ac0008970803b397402982248033004400784d7000a00742048407003100b603a8aee804f039402b8af6804700fc03f40198022002c37b40138022015c03a87df000226d2005c00b006e004c19b80d9066a1b44011400b802200140858017054200040054017800a00641504013802217fc3208d530bee0f8c0098505073e00b401b81ef07660f3c7be893d129d004e008839f0052190c00785a307660d3c1e784e50d3e004c8558fe9127a00dc0ca894e800b00446a9800509e600ca002c011002e00140478d53004e00d201dc03100a6036475e40358022023c0198d5708661f144e440338022023c03240278052009c016851321861a7a002c011011e13d46a98033000a1ffc415800100c2355c0f78235127a2a42002c0111aa6001400b8035005a0cd486280d9066d00d600887631aa613d404780350856342c04c8f48806b13d42078183151a4442019c01109ea088c6a9808f0066355c04c8d0b1056319a019c0111aa6023c3ff898e8057061c028813c803b00440258392802303f407d801d002200ec2d880fa8023016c215805b0022005c279803b006600441c5801709c212bc01487ff0a32032c01a909b00563c5201dc05b0079007e05e8e90802303ec008814100760c3c00f80c8807703ec18780cf022603f401280a501422aac01440358196144c84e403380ce10aa00bd079028241e400b80fa8063404475d81391fbd00be889899a80430434497401f81f2021a00ec0250281006e02e88ee8013022407f40078b6201c2001c009000e002c0018009000e006603a89b48017015c3ef400981e213c44058cc1004a060400480d300ee002c32091ef22624444009801b013a1094142804102d5002e07880091016034c054840f085d002627880f10302009440586bf0176006c00480992256004a004c4f101e2202c01284231eca10a40c08cc106b20684060828f1bbd001e07884ed011e001c00c800910160604368800b0c02008404c81a106b10026003808f003203aa003c01d011e021c00f800709da023c0788ccf001617ec3008609005202d4017800910161d8c2078181210e0082004c0810a0e0022017c05f005e3a2c0998eb0805f03c4015813f0449007e276801d01e2333c0738029003e180402483e8803f03c466784ed011e001c03e80b3016203ea00ec0f1011e021c29584ed0a5e43540554009817e03d40574005805e001c31382e3000a00042a94005800e00bc31382e30f7a002400f803b0066001442c90f9143a117441381b9010607cc3b780310da200d437f801d02c22f2201ac3970046024a018d08316a61b52002c02f000e00cc00f80090c4e0b8c27a87bd009e00c40028827037200d40818b53018d00c60178009007600cc3de80070c4e0b8c02790b119d2354c00f86d103de0ad44a78091016e1f6483c8827006205fc02a80e711c201d414d4033806601340034033803e002427a802f0f7a00cc2f787d9018e102c23c4055912a025c4494033800e00ec01786270ade15d41488033040900c667280690061013e1c2842a806700cc04d81d30396430c88d816a80773624003401f800e00bc31382e3003e00ec00383b1005d007e003801f009b41e4413401f809a00a400f8049a162) (ReplayFast.packedGroup 4 0x1a00bc00d004a015c00385d90022002400680250006365c00582f9000a0004714839303de00e400d8fa51d76236400e80690432431449a9036802b00340128007000a01e4008800d004a00540008019001207bc0058e29000a0e4c27882f91b2e1e94001806d0076397c46c90c4802b00340128057000e001430a400d8022003400b800b1c52015c04f400d802200b4003802701f2005404a842b001a0004227402d800a10ac013867f001b00440008009000a3d3c156801f04e60034014881f225e2a92014c01100120be4485401f80220ab400482f9147a2af200ac015000e015c5bb4015804e007c00a8006803f004400080071e9e16dc014802d061e007c0f38b72805b0044002800905f2003c2518b79165230e4310814a803f004400482f9000e003c25180f921da1c7c33e8985165a2aac5984019800e001403d4009800a0064085801f01fe00240164027850e001a00fc30f000d006600f835b0032427a00fc01f06b61f1400cc0110032088c71440198032009c00880011ab207bc0368eb8804f004400c80011ab2036c1ab835b0d820a1415882230052289c013850114a213c404c402780da3bda00cc011000200141c9801b003241146ac80388033004442c800103de136c77782ad1afd001e008800700320014007806f09ba))) (q (ReplayFast.packedGroup 3 0x4c72f400b8006208c00340038022002400582f9000e00140068d97004a13c43d2801700da000c0008e29072607bc0078e83006207d408b822e801f0044004800d004a000c00081ef001638a400b806d002a13c417c8d970f4a001c021804703e22cbc00c8c3c80070044006801700da005400484f105f2365c3d2802500ae002c00380030aee07bc00780471676294c0318c6e8033045c73b400f802200240068025001e002c001857703de13c402c801705f2365c3d28057000e00c403a806a80070044006801700da005400484f105f2009400580a9000600ac00c80431cd200740ca802080330034012805713a6) (q (ReplayFast.packedGroup 2 0x14001810b000e3d3c156801f0052004c68a4007800e0c7402b800312ca001a000c0110006015c004800108a500260018007104600240f780050006042c00980531cbd00260f780050016003c58b8011001a0024002800302160be400980230442150c7d1400f800a000c08580131f49003600280030216) (ReplayFast.packedGroup 0 0x300ea0002001c08b00ae000a000c0010b1d000e36480018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35708 : (runProg 6 (evenMask 217) (s35708,get4 s35708 0) p35708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h68 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4303 u90 90),(R Z7298 u80 80),(R u1 Z4 1)⟩,⟨Z958,(R Z5222 u93 93),Z958,Z958⟩,⟨Z1957,(R Z5675 u100 100),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6544 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4746 u76 76),(R Z7693 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5341 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2217,(R Z5821 u109 109),Z2217,Z2217⟩,⟨Z3376,(R Z6755 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z466,(R Z4853 u76 76),Z466,Z466⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5415 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3652,(R Z6857 u68 68),Z3652,Z3652⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4969 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1734,(R Z5554 u93 93),Z1734,Z1734⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6318 u80 80),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3881,Z7060,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4405 u93 93) u117 117),(R (R Z7445 u28 28) u80 80),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5246 u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1997 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6614,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z298,(R (R Z4788 u76 76) u90 90),Z298,Z298⟩,⟨Z1197,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1197,Z1197⟩,⟨Z2241,(R Z5856 u127 127),Z2241,Z2241⟩,⟨Z3428,(R (R Z6779 u68 68) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z519,(R (R Z4876 u76 76) u109 109),Z519,Z519⟩,⟨Z1553,(R (R Z5446 u100 100) u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6142,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3716,Z6889,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z745 71),(R Z4993 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R Z5574 u93 93),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6364 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4003 u76 76) u100 100),Z7082,(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4592 u109 109),Z7515,(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5277 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3197 126),Z6700,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z4814 u76 76) u93 93) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u57 Z1248 57),(R Z5380 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,(R Z5984 u68 68),Z2257,Z2257⟩,⟨Z3503,(R Z6802 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z559,(R (R Z4899 u76 76) u117 117),Z559,Z559⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5505 u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,Z6204,Z2560,Z2560⟩,⟨Z3760,Z6928,Z3760,Z3760⟩⟩,⟨⟨Z784,Z5027,Z784,Z784⟩,⟨Z1827,(R Z5593 u100 100),Z1827,Z1827⟩,⟨Z2839,Z6416,Z2839,Z2839⟩,⟨(R Z4068 u93 93),Z7145,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R Z7591 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5317 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,(R Z5791 u109 109),Z2183,Z2183⟩,⟨Z3322,(R Z6735 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4836 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5398 u90 90),Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u100 100),Z6032,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3575,(R Z6826 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z626,(R Z4939 u90 90),Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6264,Z2651,Z2651⟩,⟨Z3825,Z6985,Z3825,Z3825⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5194 u90 90) u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1895,(R Z5648 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4248,Z7211,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4315 u93 93),Z7316,(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R Z5227 u93 93) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1962 104),(R (R Z5682 u100 100) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2963 121),(R Z6568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R (R Z4768 u76 76) u90 90),(R Z7738 u28 28),Z269⟩,⟨(R u71 Z1167 71),(R Z5347 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,(R (R Z5831 u109 109) u127 127),Z2223,Z2223⟩,⟨Z3384,(R Z6760 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4860 u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 Z1455 30),(R (R Z5419 u93 93) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2418,Z6102,Z2418,Z2418⟩,⟨Z3666,(R Z6863 u68 68),Z3666,Z3666⟩⟩,⟨⟨Z705,(R Z4976 u93 93),Z705,Z705⟩,⟨Z1746,(R (R Z5561 u93 93) u109 109),Z1746,Z1746⟩,⟨(R u52 Z2677 52),(R Z6328 u80 80),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3886,Z7067,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4415 u93 93),(R Z7461 u80 80),(R u65 Z28 65)⟩,⟨Z1027,(R Z5251 u100 100),Z1027,Z1027⟩,⟨(R u104 Z2076 104),(R (R Z5701 u100 100) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3047 121),Z6628,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4792 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,(R (R Z5365 u90 90) u109 109),Z1212,Z1212⟩,⟨Z2245,(R (R Z5871 u117 117) u127 127),Z2245,Z2245⟩,⟨Z3439,(R (R Z6785 u68 68) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1558,Z5454,Z1558,Z1558⟩,⟨(R u104 Z2482 104),Z6168,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3727,Z6893,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z751 71),(R Z5000 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5579 u93 93),Z1788,Z1788⟩,⟨(R u126 Z2809 126),Z6374,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4019 u76 76) u109 109),Z7092,(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4610,Z7543,(R u1 Z45 1)⟩,⟨Z1079,(R Z5284 u127 127),Z1079,Z1079⟩,⟨Z2136,(R Z5737 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R (R Z6716 u68 68) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5385 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2261,(R (R Z5992 u28 28) u68 68),Z2261,Z2261⟩,⟨Z3521,(R (R Z6808 u28 28) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z572 u28 28),(R Z4921 u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5510 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2596,Z6218,Z2596,Z2596⟩,⟨Z3780,(R Z6937 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5035 u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1834 52),Z5610,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2850,Z6428,Z2850,Z2850⟩,⟨(R Z4092 u109 109),Z7155,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4706 u127 127),Z7598,(R u20 Z158 20)⟩,⟨(R Z1128 u94 94),(R Z5324 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,Z5796,Z2188,Z2188⟩,⟨Z3328,(R Z6740 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5402 u90 90) u127 127),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6042 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,(R Z6832 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4945 u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6280,Z2657,Z2657⟩,⟨Z3854,(R Z7038 u80 80),Z3854,Z3854⟩⟩,⟨⟨Z897,(R Z5199 u90 90),Z897,Z897⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5659 u100 100) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6504,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4266 u90 90) u100 100),Z7223,(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4383 u93 93),(R Z7403 u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z5232 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1968,(R Z5687 u100 100),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6580,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4776 u76 76) u109 109),(R Z7755 u28 28),Z290⟩,⟨(R u71 Z1174 71),(R (R Z5351 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z5838,Z2230,Z2230⟩,⟨Z3390,(R Z6765 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4865 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,⟨Z3675,(R Z6870 u68 68),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),(R Z4983 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z5566 u93 93),Z1758,Z1758⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6346 u80 80),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z7072 u28 28) u80 80),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4486 u100 100),(R Z7483 u80 80),(R u65 Z32 65)⟩,⟨Z1044,(R Z5255 u100 100),Z1044,Z1044⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5706 u100 100) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3060 121),Z6644,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4796 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R Z5371 u90 90),Z1228,Z1228⟩,⟨Z2249,(R Z5960 u68 68),Z2249,Z2249⟩,⟨Z3446,(R (R Z6790 u68 68) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z545,(R Z4886 u76 76),Z545,Z545⟩,⟨Z1568,(R Z5463 u127 127),Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z6898,Z3737,Z3737⟩⟩,⟨⟨Z774,Z5012,Z774,Z774⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 Z2816 126),Z6386,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4034 u76 76) u117 117),Z7101,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4632 u109 109),(R Z7578 u28 28),(R u65 Z69 65)⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6720 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R (R Z5389 u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2267,(R Z6002 u68 68),Z2267,Z2267⟩,⟨Z3534,(R Z6812 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z606,Z4927,Z606,Z606⟩,⟨Z1614,(R Z5515 u93 93),Z1614,Z1614⟩,⟨(R Z2610 u116 116),(R Z6236 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3805,Z6952,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1873,(R (R Z5631 u109 109) u127 127),Z1873,Z1873⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6448,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R Z4191 u90 90),(R Z7188 u80 80),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z194,(R Z4734 u76 76),Z7615,Z194⟩,⟨(R u7 Z1137 7),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R Z5806 u127 127),Z2198,Z2198⟩,⟨Z3341,(R Z6745 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4844 u76 76) u100 100),Z440,Z440⟩,⟨Z1390,(R Z5406 u90 90),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,(R (R Z6841 u28 28) u68 68),Z3632,Z3632⟩⟩,⟨⟨Z654,(R Z4949 u90 90),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),(R Z6296 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,Z7046,Z3861,Z3861⟩⟩,⟨⟨(R Z913 u84 84),(R Z5203 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5666 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6518,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4279 u90 90),(R Z7253 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4392 u93 93) u109 109),(R Z7416 u80 80),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5236,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1992 7),(R Z5693 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R (R Z4784 u76 76) u90 90),Z7800,Z294⟩,⟨(R u20 Z1187 20),(R (R (R Z5355 u90 90) u100 100) u109 109),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2237,(R (R Z5849 u117 117) u127 127),Z2237,Z2237⟩,⟨Z3422,(R Z6772 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z514,(R Z4871 u76 76),Z514,Z514⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5435 u109 109),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6128,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3710,Z6885,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),Z4988,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R Z5570 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6354,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7076 u80 80),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,Z7497,(R u1 Z36 1)⟩,⟨Z1050,Z5265,Z1050,Z1050⟩,⟨(R u57 Z2089 57),(R Z5716 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6664,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4803 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R Z5376 u90 90),Z1232,Z1232⟩,⟨Z2253,(R (R Z5972 u68 68) u80 80),Z2253,Z2253⟩,⟨Z3472,(R (R Z6796 u28 28) u68 68),Z3472,Z3472⟩⟩,⟨⟨Z551,(R Z4892 u76 76),Z551,Z551⟩,⟨Z1579,Z5494,Z1579,Z1579⟩,⟨(R u121 Z2542 121),(R Z6194 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R Z6922 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z780,Z5018,Z780,Z780⟩,⟨Z1820,(R Z5588 u100 100),Z1820,Z1820⟩,⟨Z2826,Z6404,Z2826,Z2826⟩,⟨(R (R Z4046 u76 76) u127 127),Z7125,(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4648 u109 109) u127 127),Z7585,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z2173,(R Z5766 u109 109),Z2173,Z2173⟩,⟨Z3318,(R Z6731 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z4832 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5394 u90 90) u109 109),Z1372,Z1372⟩,⟨Z2280,(R Z6016 u68 68),Z2280,Z2280⟩,⟨Z3568,(R Z6818 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z620,Z4934,Z620,Z620⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5520 u93 93) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2619 52),Z6252,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3820,(R Z6961 u28 28),Z3820,Z3820⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5053 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5636,Z1885,Z1885⟩,⟨(R u104 Z2907 104),Z6464,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨Z4211,(R Z7198 u80 80),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4739 u76 76) u100 100),Z7631,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z5814,Z2209,Z2209⟩,⟨Z3355,(R Z6751 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z456,(R (R (R Z4848 u76 76) u100 100) u127 127),Z456,Z456⟩,⟨Z1427,(R Z5410 u90 90),Z1427,Z1427⟩,⟨(R Z2396 u109 109),Z6070,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3644,(R Z6848 u68 68),Z3644,Z3644⟩⟩,⟨⟨(R u30 Z666 30),(R Z4958 u109 109),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1723,(R Z5544 u93 93),Z1723,Z1723⟩,⟨Z2665,(R Z6308 u80 80),Z2665,Z2665⟩,⟨Z3866,Z7054,Z3866,Z3866⟩⟩,⟨⟨Z917,(R (R Z5207 u90 90) u127 127),Z917,Z917⟩,⟨(R u104 Z1951 104),(R Z5670 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2955 121),(R Z6534 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4295 u90 90),Z7287,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4307 u90 90),(R Z7299 u80 80),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5223 u93 93) u100 100),Z961,Z961⟩,⟨Z1959,(R Z5678 u100 100),Z1959,Z1959⟩,⟨(R u121 Z2960 121),(R Z6548 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R Z4748 u76 76),Z7705,Z247⟩,⟨(R u71 Z1161 71),(R (R Z5344 u90 90) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,(R (R Z5827 u109 109) u127 127),Z2219,Z2219⟩,⟨Z3378,(R Z6756 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z473,(R Z4857 u76 76),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5416 u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z6086,Z2407,Z2407⟩,⟨Z3656,(R Z6859 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4971 u93 93) u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1735,(R (R Z5555 u93 93) u117 117),Z1735,Z1735⟩,⟨(R u52 Z2674 52),(R Z6320 u80 80),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3882,Z7061,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4406 u93 93) u117 117),(R (R Z7446 u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z1023,(R Z5247 u100 100),Z1023,Z1023⟩,⟨(R u104 Z2070 104),(R (R Z5698 u100 100) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3032 57),Z6616,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4789 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1200 20),(R (R Z5360 u90 90) u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨Z3430,(R (R Z6780 u68 68) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z531,(R (R Z4877 u76 76) u109 109),Z531,Z531⟩,⟨Z1554,(R Z5447 u100 100),Z1554,Z1554⟩,⟨(R (R Z2477 u46 46) u64 64),Z6144,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3718,Z6890,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4994 u100 100) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,(R Z5575 u93 93),Z1771,Z1771⟩,⟨(R (R Z2743 u54 54) u61 61),Z6368,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4006 u76 76),Z7084,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4594,Z7518,(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5279,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5724 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),Z6708,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z334,(R (R Z4815 u76 76) u93 93),Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z5382 u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z5986 u68 68),Z2258,Z2258⟩,⟨Z3505,(R Z6803 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z561,(R (R (R Z4900 u76 76) u117 117) u127 127),Z561,Z561⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5507 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u52 Z2576 52),Z6206,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3762,(R Z6932 u80 80),Z3762,Z3762⟩⟩,⟨⟨Z811,(R Z5028 u127 127),Z811,Z811⟩,⟨(R u52 Z1828 52),(R Z5596 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2840,Z6420,Z2840,Z2840⟩,⟨Z4083,Z7148,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R Z7593 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5319 u90 90) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,(R (R Z5792 u109 109) u117 117),Z2185,Z2185⟩,⟨Z3324,(R Z6737 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4837 u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R (R Z5399 u90 90) u117 117),Z1377,Z1377⟩,⟨(R (R Z2294 u76 76) u100 100),Z6034,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3579,(R (R Z6829 u28 28) u68 68),Z3579,Z3579⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4940 u90 90) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5525 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6266,Z2652,Z2652⟩,⟨Z3830,Z6988,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z875 20),(R Z5195 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1897,(R (R Z5649 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4259 u90 90) u93 93),Z7216,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4316 u93 93),(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z5228 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1963 104),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2964 121),Z6570,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,(R (R Z4770 u76 76) u93 93),(R Z7740 u28 28),Z270⟩,⟨(R u71 Z1169 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2224,Z2224⟩,⟨Z3385,(R Z6761 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4861 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5423 u93 93) u109 109),Z1461,Z1461⟩,⟨Z2423,Z6104,Z2423,Z2423⟩,⟨Z3668,(R Z6865 u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z707 7),(R Z4977 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1755,Z1755⟩,⟨(R u52 Z2678 52),(R Z6334 u80 80),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨(R Z3974 u76 76),(R Z7068 u80 80),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u93 93) u127 127),(R Z7468 u80 80),(R u65 Z29 65)⟩,⟨Z1032,(R Z5252 u100 100),Z1032,Z1032⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5703 u100 100) u117 117),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z3048 121),Z6632,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4793 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1217,(R Z5366 u90 90),Z1217,Z1217⟩,⟨Z2246,(R Z5954 u68 68),Z2246,Z2246⟩,⟨Z3441,(R (R Z6786 u68 68) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z541 u76 76),(R Z4883 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1560,(R Z5456 u109 109),Z1560,Z1560⟩,⟨(R u104 Z2485 104),Z6172,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3729,Z6894,Z3729,Z3729⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5001 u100 100) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1790,(R (R Z5580 u93 93) u127 127),Z1790,Z1790⟩,⟨(R u126 Z2812 126),Z6376,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4022 u76 76),Z7096,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,Z7548,(R u65 Z66 65)⟩,⟨Z1082,(R Z5286 u109 109),Z1082,Z1082⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6717 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4819 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R (R Z5386 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2262,(R Z5996 u68 68),Z2262,Z2262⟩,⟨Z3522,(R Z6809 u68 68),Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4923 u93 93),Z599,Z599⟩,⟨Z1606,(R Z5511 u93 93),Z1606,Z1606⟩,⟨Z2605,Z6220,Z2605,Z2605⟩,⟨Z3782,(R Z6938 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),Z5036,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1838 52),Z5615,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2858,Z6436,Z2858,Z2858⟩,⟨Z4098,Z7159,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4707 u127 127),Z7602,(R u20 Z160 20)⟩,⟨Z1129,(R (R Z5327 u90 90) u93 93),Z1129,Z1129⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨Z3333,(R Z6741 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4841 u76 76) u100 100) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6044 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,(R Z6835 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4946 u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5529 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6284,Z2658,Z2658⟩,⟨Z3858,Z7040,Z3858,Z3858⟩⟩,⟨⟨Z909,(R (R Z5200 u90 90) u109 109),Z909,Z909⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5661 u100 100),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6506,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4267 u90 90) u100 100),Z7224,(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4387 u93 93),(R Z7407 u80 80),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5233 u93 93),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1969,(R Z5688 u100 100),Z1969,Z1969⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨Z291,(R Z4778 u76 76),Z7769,Z291⟩,⟨(R u71 Z1175 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,(R Z5842 u127 127),Z2232,Z2232⟩,⟨Z3412,(R Z6767 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z493,(R Z4866 u76 76),Z493,Z493⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5430 u93 93) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6116,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3677,(R Z6871 u68 68),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),Z4985,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),(R Z5567 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6348 u80 80),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7073 u80 80),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4504 u100 100),Z7490,(R u65 Z33 65)⟩,⟨Z1046,(R Z5256 u100 100),Z1046,Z1046⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R (R Z5707 u100 100) u127 127),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3071,Z6650,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4797 u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R Z5372 u90 90) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R Z5962 u68 68),Z2250,Z2250⟩,⟨Z3469,(R Z6793 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z547,(R Z4887 u76 76),Z547,Z547⟩,⟨Z1574,(R Z5482 u109 109),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,Z6900,Z3738,Z3738⟩⟩,⟨⟨Z775,(R Z5013 u109 109),Z775,Z775⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5584 u93 93),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2818 126),Z6392,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4038 u76 76),Z7104,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4636 u109 109) u117 117),Z7579,(R u65 Z70 65)⟩,⟨Z1105,Z5300,Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z5759,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6721 u28 28) u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4823 u76 76) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1368,(R (R Z5390 u90 90) u109 109),Z1368,Z1368⟩,⟨Z2269,(R Z6004 u68 68),Z2269,Z2269⟩,⟨Z3546,(R Z6814 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨Z1637,(R (R Z5517 u93 93) u117 117),Z1637,Z1637⟩,⟨Z2611,Z6240,Z2611,Z2611⟩,⟨Z3806,Z6953,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R Z5041 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1874,Z5632,Z1874,Z1874⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6452,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4192 u90 90),(R Z7191 u80 80),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4735 u76 76) u90 90),Z7617,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R Z5807 u117 117),Z2202,Z2202⟩,⟨Z3351,(R Z6748 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z443,(R (R (R Z4845 u76 76) u100 100) u117 117),Z443,Z443⟩,⟨Z1391,(R (R Z5407 u90 90) u127 127),Z1391,Z1391⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R (R Z6842 u28 28) u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u30 Z655 30),(R Z4950 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1703 65),(R Z5536 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),(R Z6300 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3862,Z7047,Z3862,Z3862⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5204 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5667 u100 100),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6520,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7254 u28 28),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4399 u93 93),(R Z7419 u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),Z5241,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6602,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R (R (R Z4785 u76 76) u90 90) u93 93),Z7812,Z295⟩,⟨(R u20 Z1193 20),(R (R Z5356 u90 90) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2238,(R Z5852 u127 127),Z2238,Z2238⟩,⟨Z3424,(R Z6773 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z515,(R (R Z4872 u76 76) u117 117),Z515,Z515⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6132 u28 28),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3712,(R Z6886 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,(R (R Z5571 u93 93) u127 127),Z1763,Z1763⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6356,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7078 u80 80),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4562,Z7505,(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z5271,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),(R Z5717 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6672,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4805 u76 76) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),(R Z5377 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2254,(R Z5974 u68 68),Z2254,Z2254⟩,⟨Z3473,(R Z6798 u68 68),Z3473,Z3473⟩⟩,⟨⟨Z553,(R (R Z4893 u76 76) u127 127),Z553,Z553⟩,⟨Z1584,Z5496,Z1584,Z1584⟩,⟨(R u121 Z2547 121),(R Z6196 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,Z6923,Z3757,Z3757⟩⟩,⟨⟨Z781,Z5019,Z781,Z781⟩,⟨(R u52 Z1821 52),(R (R Z5590 u100 100) u109 109),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2827,Z6408,Z2827,Z2827⟩,⟨(R Z4059 u90 90),(R Z7130 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R Z5306 u127 127),Z1115,Z1115⟩,⟨Z2175,Z5772,Z2175,Z2175⟩,⟨Z3319,(R Z6732 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4833 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5395 u90 90) u109 109),Z1373,Z1373⟩,⟨(R Z2289 u100 100),(R Z6020 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3569,(R Z6821 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5521 u93 93) u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2620 52),(R Z6256 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3821,Z6964,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z5637 u127 127),Z1888,Z1888⟩,⟨(R u104 Z2914 104),Z6468,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4224 u109 109),Z7202,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4742 u76 76),Z7636,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5337 u90 90) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5816 u127 127),Z2210,Z2210⟩,⟨Z3372,(R Z6752 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4849 u76 76),Z459,Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5412 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3645,(R Z6849 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z683,(R Z4962 u117 117),Z683,Z683⟩,⟨Z1724,(R (R Z5547 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u52 Z2669 52),(R (R Z6310 u28 28) u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3868,Z7055,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z926 20),(R Z5208 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1952 104),(R (R Z5672 u100 100) u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2956 121),(R Z6536 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R Z7293 u80 80),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u90 90),(R Z7300 u80 80),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5224 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,(R (R Z5679 u100 100) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2961 121),(R Z6556 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4749 u76 76),Z7708,Z267⟩,⟨(R u71 Z1163 71),(R Z5345 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2220,(R (R Z5828 u109 109) u117 117),Z2220,Z2220⟩,⟨Z3380,(R Z6757 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z484,(R (R Z4858 u76 76) u127 127),Z484,Z484⟩,⟨(R u30 Z1449 30),(R (R Z5417 u90 90) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2412,Z6092,Z2412,Z2412⟩,⟨Z3661,(R Z6860 u68 68),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R Z4972 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R (R Z5558 u93 93) u127 127),Z1743,Z1743⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6324 u80 80),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3883,Z7064,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4407 u93 93) u117 117),(R (R Z7449 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z1024,(R Z5248 u100 100),Z1024,Z1024⟩,⟨(R u104 Z2071 104),(R Z5699 u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3034 57),Z6620,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4790 u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1201 20),(R (R Z5361 u90 90) u100 100),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,⟨Z3433,(R (R Z6782 u68 68) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z535,(R (R (R Z4879 u76 76) u109 109) u117 117),Z535,Z535⟩,⟨Z1555,(R Z5451 u100 100),Z1555,Z1555⟩,⟨(R (R Z2479 u40 40) u64 64),Z6148,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3719,(R Z6891 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u71 Z748 71),(R Z4995 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R (R Z5577 u93 93) u117 117),Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z6370,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4010 u76 76),Z7087,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4602,(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z5725 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R Z6713 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4816 u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5383 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z5988 u68 68),Z2259,Z2259⟩,⟨Z3517,(R Z6805 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z564,(R Z4901 u76 76),Z564,Z564⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5508 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6208,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z6933 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5032 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1832 52),(R (R Z5597 u100 100) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2848,Z6422,Z2848,Z2848⟩,⟨(R Z4090 u109 109),Z7152,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4672 u127 127),(R Z7594 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5321 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,(R Z5794 u109 109),Z2186,Z2186⟩,⟨Z3325,(R (R Z6738 u28 28) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4838 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5400 u90 90),Z1378,Z1378⟩,⟨Z2310,Z6036,Z2310,Z2310⟩,⟨Z3608,(R Z6830 u68 68),Z3608,Z3608⟩⟩,⟨⟨(R Z647 u109 109),(R Z4943 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6268,Z2655,Z2655⟩,⟨Z3835,Z7009,Z3835,Z3835⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5196 u90 90) u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5652 u127 127),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u57 Z2945 57),(R Z6496 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7217 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4371 u93 93),Z7370,(R u1 Z14 1)⟩,⟨Z969,(R Z5229 u93 93),Z969,Z969⟩,⟨(R u104 Z1965 104),(R (R Z5685 u100 100) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4772 u76 76) u100 100),(R Z7750 u28 28),Z287⟩,⟨(R u71 Z1171 71),(R Z5349 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2225,(R (R Z5836 u109 109) u127 127),Z2225,Z2225⟩,⟨Z3386,(R Z6763 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4862 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2425,Z6108,Z2425,Z2425⟩,⟨Z3672,(R Z6866 u68 68),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4978 u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R (R Z5564 u93 93) u109 109),Z1756,Z1756⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6336 u80 80),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨(R Z3975 u76 76),(R Z7069 u80 80),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u93 93) u127 127),(R Z7471 u80 80),(R u65 Z30 65)⟩,⟨Z1034,(R Z5253 u100 100),Z1034,Z1034⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z3058 121),Z6638,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4794 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R Z5367 u90 90),Z1223,Z1223⟩,⟨Z2247,(R Z5956 u68 68),Z2247,Z2247⟩,⟨Z3443,(R (R Z6787 u68 68) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z543 u76 76),(R Z4884 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1562,Z5457,Z1562,Z1562⟩,⟨(R u104 Z2491 104),(R Z6176 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3733,Z6895,Z3733,Z3733⟩⟩,⟨⟨Z770,Z5010,Z770,Z770⟩,⟨Z1791,(R (R Z5581 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z6378,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4026 u76 76),(R Z7097 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4624 u109 109),Z7561,(R u65 Z67 65)⟩,⟨Z1088,(R Z5287 u109 109),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5752 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3230,(R Z6718 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4820 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5387 u90 90),Z1358,Z1358⟩,⟨Z2264,(R Z5998 u68 68),Z2264,Z2264⟩,⟨Z3524,(R Z6810 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z603,Z4924,Z603,Z603⟩,⟨(R u30 Z1608 30),(R (R Z5513 u93 93) u109 109),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2607 u116 116),Z6224,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3793,(R Z6939 u80 80),Z3793,Z3793⟩⟩,⟨⟨(R u65 Z843 65),Z5037,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1840 u40 40),(R (R Z5628 u109 109) u117 117),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6440,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4105 u117 117),Z7160,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4716 u117 117),Z7605,(R u20 Z161 20)⟩,⟨(R u7 Z1132 7),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z3337,(R Z6742 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4842 u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5404 u90 90) u117 117),Z1388,Z1388⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z6836 u68 68),Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z4947 u90 90),Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5530 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6292,Z2659,Z2659⟩,⟨Z3859,Z7042,Z3859,Z3859⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5201 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,(R Z5663 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6508,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4271 u90 90),Z7226,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4390 u93 93) u109 109),(R Z7412 u80 80),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R (R Z5234 u93 93) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1975,(R Z5691 u100 100),Z1975,Z1975⟩,⟨(R u57 Z3019 57),Z6588,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z292,(R Z4781 u76 76),Z7797,Z292⟩,⟨Z1182,(R (R Z5353 u90 90) u100 100),Z1182,Z1182⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨Z3413,(R (R Z6769 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z499,(R (R Z4868 u76 76) u109 109),Z499,Z499⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6120,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3707,(R Z6878 u68 68),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),Z4986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2683 52),Z6350,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨(R Z3990 u76 76),(R Z7074 u80 80),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4531,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z1047,(R (R Z5257 u100 100) u127 127),Z1047,Z1047⟩,⟨Z2083,(R Z5709 u109 109),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6652,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),(R (R Z5374 u90 90) u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2251,(R Z5964 u68 68),Z2251,Z2251⟩,⟨Z3470,(R Z6794 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z548,(R (R Z4888 u76 76) u127 127),Z548,Z548⟩,⟨Z1577,(R (R Z5484 u109 109) u117 117),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3739,Z6918,Z3739,Z3739⟩⟩,⟨⟨Z777,Z5015,Z777,Z777⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5585 u93 93) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2821 u117 117),Z6398,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4042 u76 76),Z7111,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4644 u109 109),Z7581,(R u65 Z71 65)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨Z2164,(R Z5762 u109 109),Z2164,Z2164⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6724 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4824 u76 76) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,(R (R Z5391 u90 90) u109 109),Z1369,Z1369⟩,⟨Z2271,(R Z6008 u68 68),Z2271,Z2271⟩,⟨Z3550,(R Z6815 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5518 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6244,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3808,Z6955,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z851 65),(R Z5047 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1876,Z5633,Z1876,Z1876⟩,⟨Z2878,(R Z6456 u28 28),Z2878,Z2878⟩,⟨(R Z4199 u93 93),(R (R Z7192 u28 28) u80 80),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4736 u76 76),Z7627,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5810 u127 127),Z2207,Z2207⟩,⟨Z3352,(R (R Z6749 u68 68) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z452,(R (R Z4846 u76 76) u100 100),Z452,Z452⟩,⟨Z1392,(R (R Z5408 u90 90) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R Z6064 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,(R (R Z6844 u28 28) u68 68),Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R Z4951 u90 90) u127 127),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),(R Z6302 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3863,Z7049,Z3863,Z3863⟩⟩,⟨⟨(R Z915 u90 90),(R Z5205 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5668 u100 100) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6524,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4291 u90 90),Z7265,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4402 u93 93),(R Z7422 u80 80),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5243 u117 117),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1995 7),(R Z5695 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6604,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,(R (R Z4786 u76 76) u90 90),Z7827,Z296⟩,⟨(R u20 Z1194 20),(R (R Z5357 u90 90) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2239,Z5854,Z2239,Z2239⟩,⟨Z3425,(R Z6775 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z517,(R Z4874 u76 76),Z517,Z517⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5441,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2454,Z6136,Z2454,Z2454⟩,⟨Z3713,Z6887,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R Z4990 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R Z5572 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2687 52),Z6360,(R u52 Z2687 52),(R u52 Z2687 52)⟩,⟨(R Z3998 u76 76),(R Z7079 u80 80),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,Z7508,(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),Z5274,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),Z5719,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3120 u128 128),Z6692,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4806 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),(R (R Z5378 u90 90) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2255,(R Z5976 u68 68),Z2255,Z2255⟩,⟨Z3500,(R Z6799 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z555,(R (R Z4894 u76 76) u117 117),Z555,Z555⟩,⟨Z1585,Z5500,Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,Z6924,Z3758,Z3758⟩⟩,⟨⟨Z782,(R Z5021 u109 109),Z782,Z782⟩,⟨Z1822,(R Z5591 u100 100),Z1822,Z1822⟩,⟨Z2830,(R Z6410 u28 28),Z2830,Z2830⟩,⟨(R Z4060 u90 90),(R Z7133 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z5313 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨Z3320,(R (R Z6733 u68 68) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4834 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6028 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3570,(R Z6822 u68 68),Z3570,Z3570⟩⟩,⟨⟨Z623,(R Z4937 u90 90),Z623,Z623⟩,⟨Z1659,(R (R Z5522 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u52 Z2623 52),Z6260,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3823,Z6975,Z3823,Z3823⟩⟩,⟨⟨Z859,(R Z5056 u127 127),Z859,Z859⟩,⟨Z1893,Z5638,Z1893,Z1893⟩,⟨(R u104 Z2920 104),Z6472,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4231,Z7204,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4743 u76 76) u109 109),Z7639,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5817 u109 109),Z2212,Z2212⟩,⟨Z3373,(R Z6753 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z461,(R Z4850 u76 76),Z461,Z461⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3647,(R Z6853 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z696,(R Z4966 u93 93),Z696,Z696⟩,⟨Z1726,(R Z5549 u93 93),Z1726,Z1726⟩,⟨(R u52 (R u20 Z2670 20) 52),(R (R Z6312 u28 28) u80 80),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3875,(R Z7058 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z928,Z5216,Z928,Z928⟩,⟨(R u104 Z1953 104),(R Z5673 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2957 121),(R Z6538 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7294 u80 80),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4311 u90 90) u127 127),(R Z7303 u80 80),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5225 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1961 104),(R (R Z5680 u100 100) u109 109),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4750 u76 76) u127 127),Z7714,Z268⟩,⟨(R u71 Z1165 71),(R Z5346 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2222,(R Z5829 u109 109),Z2222,Z2222⟩,⟨Z3382,(R Z6758 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4859 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5418 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2413,Z6100,Z2413,Z2413⟩,⟨Z3663,(R Z6862 u68 68),Z3663,Z3663⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4975 u93 93) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1744,(R (R Z5560 u93 93) u109 109),Z1744,Z1744⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6326 u80 80),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3885,Z7065,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4408 u93 93) u117 117),(R Z7460 u80 80),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z5250 u100 100) u109 109),Z1025,Z1025⟩,⟨(R u104 Z2072 104),(R Z5700 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3046 121),Z6626,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1206,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1206,Z1206⟩,⟨Z2244,(R Z5867 u127 127),Z2244,Z2244⟩,⟨Z3434,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z538,(R (R Z4881 u76 76) u109 109),Z538,Z538⟩,⟨Z1557,(R (R Z5453 u100 100) u127 127),Z1557,Z1557⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6160,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3725,Z6892,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z749 71),(R Z4997 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R Z5578 u93 93),Z1787,Z1787⟩,⟨(R Z2745 u61 61),Z6372,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4014 u76 76),Z7091,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4603,Z7542,(R u1 Z44 1)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨(R Z2131 u109 109),(R (R Z5731 u109 109) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3205 126),(R Z6715 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4817 u76 76) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5384 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2260,(R (R Z5990 u28 28) u68 68),Z2260,Z2260⟩,⟨Z3519,(R Z6807 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4903 u76 76) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1604 u127 127),(R (R Z5509 u93 93) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2592,Z6212,Z2592,Z2592⟩,⟨Z3776,(R (R Z6936 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R Z5034 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z5606,Z1833,Z1833⟩,⟨Z2849,Z6424,Z2849,Z2849⟩,⟨(R Z4091 u109 109),Z7154,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4702,(R Z7596 u28 28),(R u20 Z157 20)⟩,⟨(R Z1127 u94 94),(R (R Z5323 u90 90) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,(R (R Z5795 u109 109) u127 127),Z2187,Z2187⟩,⟨Z3326,(R Z6739 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4839 u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5401 u90 90),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z6040,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,(R Z6831 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4944 u90 90) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5527 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z6272,Z2656,Z2656⟩,⟨Z3840,Z7037,Z3840,Z3840⟩⟩,⟨⟨(R u20 Z879 20),(R Z5198 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5658 u100 100),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4263 u90 90),Z7220,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4374 u93 93) u100 100),Z7392,(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R Z5230 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z1966 104),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z289,(R Z4774 u76 76),(R Z7753 u28 28),Z289⟩,⟨(R u71 Z1172 71),(R Z5350 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,(R (R Z5837 u109 109) u127 127),Z2226,Z2226⟩,⟨Z3388,(R (R Z6764 u68 68) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),(R Z4863 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5427 u93 93) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2427,(R Z6112 u80 80),Z2427,Z2427⟩,⟨Z3674,(R Z6868 u68 68),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z713 7),(R Z4979 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1757,Z1757⟩,⟨(R u52 Z2680 52),(R Z6340 u80 80),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨(R Z3976 u76 76),(R Z7071 u80 80),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4478 u100 100),(R Z7476 u80 80),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5254 u100 100) u117 117),Z1038,Z1038⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5705 u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z3059 121),Z6640,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R Z5369 u90 90) u117 117),Z1224,Z1224⟩,⟨Z2248,(R Z5958 u68 68),Z2248,Z2248⟩,⟨Z3445,(R (R Z6789 u68 68) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4885 u76 76) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1566,Z5458,Z1566,Z1566⟩,⟨(R (R Z2503 u80 80) u128 128),Z6178,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3735,Z6897,Z3735,Z3735⟩⟩,⟨⟨Z771,(R Z5011 u127 127),Z771,Z771⟩,⟨Z1805,(R (R Z5582 u93 93) u117 117),Z1805,Z1805⟩,⟨(R u126 Z2815 126),Z6380,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4030 u76 76),Z7100,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4630 u109 109),(R Z7568 u28 28),(R u65 Z68 65)⟩,⟨(R Z1099 u54 54),(R (R Z5288 u109 109) u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5754,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,(R Z6719 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4821 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5388 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2265,(R Z6000 u68 68),Z2265,Z2265⟩,⟨Z3525,(R Z6811 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z605,(R Z4925 u100 100),Z605,Z605⟩,⟨(R u30 Z1609 30),(R Z5514 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2608 u116 116),Z6232,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3803,(R Z6942 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),Z5039,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5630 u109 109),Z1871,Z1871⟩,⟨(R (R Z2874 u103 103) u117 117),Z6446,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4116,Z7167,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4719 u117 117) u127 127),Z7614,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5804,Z2196,Z2196⟩,⟨Z3339,(R Z6744 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R Z4843 u76 76) u100 100),Z436,Z436⟩,⟨Z1389,(R Z5405 u90 90),Z1389,Z1389⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,(R (R Z6840 u28 28) u68 68),Z3620,Z3620⟩⟩,⟨⟨Z653,(R (R Z4948 u90 90) u117 117),Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),(R Z6294 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,(R Z7043 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5202 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5665 u100 100),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6512,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4275 u90 90),Z7244,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4391 u93 93) u109 109),(R (R Z7413 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5235 u100 100),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1990 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6592,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4782 u76 76),Z7799,Z293⟩,⟨(R u20 Z1183 20),(R (R Z5354 u90 90) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2236,(R Z5847 u117 117),Z2236,Z2236⟩,⟨Z3415,(R Z6770 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z503,(R Z4869 u76 76),Z503,Z503⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5433,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6124,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3708,Z6884,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R Z4987 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R Z5569 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6352,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7075 u80 80),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z35,Z4543,Z7494,Z35⟩,⟨Z1049,Z5262,Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,Z6660,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4799 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1231 u84 84),(R Z5375 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2252,(R Z5968 u68 68),Z2252,Z2252⟩,⟨Z3471,(R Z6795 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z550,(R Z4889 u76 76),Z550,Z550⟩,⟨Z1578,(R (R Z5487 u109 109) u127 127),Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z6192,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,Z6919,Z3754,Z3754⟩⟩,⟨⟨Z779,Z5016,Z779,Z779⟩,⟨(R Z1817 u103 103),(R (R Z5586 u93 93) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2825,Z6400,Z2825,Z2825⟩,⟨(R Z4044 u76 76),Z7124,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4646 u109 109) u127 127),Z7584,Z88⟩,⟨Z1109,(R Z5302 u127 127),Z1109,Z1109⟩,⟨Z2171,(R Z5765 u109 109),Z2171,Z2171⟩,⟨Z3317,(R Z6727 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R (R Z4825 u76 76) u93 93) u127 127),Z387,Z387⟩,⟨Z1370,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1370,Z1370⟩,⟨Z2274,(R Z6014 u68 68),Z2274,Z2274⟩,⟨Z3564,(R Z6817 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z618,Z4931,Z618,Z618⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5519 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩,⟨Z3809,Z6960,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z853 65),(R Z5052 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5635,Z1879,Z1879⟩,⟨(R u52 Z2885 52),Z6460,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4200 u93 93),(R Z7194 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4737 u76 76) u93 93),Z7629,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5335 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,(R (R Z5813 u117 117) u127 127),Z2208,Z2208⟩,⟨Z3353,(R Z6750 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z453,(R (R Z4847 u76 76) u100 100),Z453,Z453⟩,⟨Z1393,(R Z5409 u90 90),Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z6068,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R (R Z6845 u28 28) u68 68),Z3642,Z3642⟩⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨Z1712,(R Z5539 u93 93),Z1712,Z1712⟩,⟨(R Z2664 u116 116),(R Z6304 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3864,Z7050,Z3864,Z3864⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5206 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5669 u100 100),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6532,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4294 u90 90),Z7275,(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4403 u93 93),(R (R Z7444 u28 28) u80 80),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5245,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1996 7),(R Z5696 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6606,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z297,(R (R (R Z4787 u76 76) u90 90) u100 100),Z7831,Z297⟩,⟨(R u20 Z1195 20),(R (R Z5358 u90 90) u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2240,Z5855,Z2240,Z2240⟩,⟨Z3427,(R Z6776 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z518,(R (R Z4875 u76 76) u127 127),Z518,Z518⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5442 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2461,Z6138,Z2461,Z2461⟩,⟨Z3715,Z6888,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R Z4992 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5573 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2735,(R Z6362 u28 28),Z2735,Z2735⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7081 u80 80),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4590 u109 109),(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5275,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6698,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4813 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R Z5379 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z5980 u68 68),Z2256,Z2256⟩,⟨Z3501,(R Z6800 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z557,(R (R Z4897 u76 76) u127 127),Z557,Z557⟩,⟨(R Z1600 u93 93),(R Z5502 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u117 117),Z6202,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3759,Z6925,Z3759,Z3759⟩⟩,⟨⟨Z783,Z5024,Z783,Z783⟩,⟨(R u52 Z1826 52),(R Z5592 u100 100),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩,⟨(R Z4067 u93 93),Z7138,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4662,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R (R Z5315 u90 90) u100 100),Z1121,Z1121⟩,⟨Z2180,(R Z5790 u109 109),Z2180,Z2180⟩,⟨Z3321,(R Z6734 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4835 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5397 u90 90),Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u100 100),Z6030,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3572,(R Z6823 u68 68),Z3572,Z3572⟩⟩,⟨⟨Z625,(R (R Z4938 u90 90) u93 93),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5523 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6262,Z2632,Z2632⟩,⟨Z3824,Z6978,Z3824,Z3824⟩⟩,⟨⟨Z864,(R Z5193 u90 90),Z864,Z864⟩,⟨Z1894,Z5640,Z1894,Z1894⟩,⟨(R (R Z2926 u116 116) u128 128),Z6480,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4243,Z7207,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4745 u76 76),(R Z7689 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2216,(R Z5818 u109 109),Z2216,Z2216⟩,⟨Z3375,(R (R Z6754 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z462,(R (R Z4851 u76 76) u109 109),Z462,Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z6076,Z2403,Z2403⟩,⟨Z3651,(R Z6856 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4967 u93 93) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1729,(R (R Z5551 u93 93) u109 109),Z1729,Z1729⟩,⟨(R u52 Z2672 52),(R Z6316 u80 80),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3880,Z7059,Z3880,Z3880⟩⟩,⟨⟨Z943,(R Z5221 u127 127),Z943,Z943⟩,⟨(R u104 Z1954 104),(R Z5674 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2958 121),(R Z6542 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R Z7297 u28 28) u80 80),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35708 ok35708)
