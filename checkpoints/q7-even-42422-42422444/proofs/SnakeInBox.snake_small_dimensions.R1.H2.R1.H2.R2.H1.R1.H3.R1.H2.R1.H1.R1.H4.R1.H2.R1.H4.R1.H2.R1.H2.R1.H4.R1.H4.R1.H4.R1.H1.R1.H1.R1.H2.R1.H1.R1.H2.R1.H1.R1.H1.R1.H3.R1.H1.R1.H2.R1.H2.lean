import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31423 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112155286781963) (lf 155653) (lf 155653)) (node (lf 94569476931722) (lf 9150548925446248644652) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 138002265882656) (lf 7449731143) (lf 7449731143)) (node (lf 13577312604388730732592) (lf 828759099465662500) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269899) (lf 125353654567012) (lf 1269899) (lf 1269899)) (node (lf 12416491669) (lf 7896161336625625464904) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951382) (lf 138002265882694) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 14161207443) (lf 954848890023739420) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 8486511197877514797142) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 999873890375745544) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 6375596059) (lf 136352864600136) (lf 6375596059) (lf 6375596059)) (node (lf 5436416009) (lf 1130484879725854732) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642343) (lf 936849887495585812) (lf 66528037642343) (lf 66528037642343)) (lf 3539325))) (node (node (node (lf 1597575) (lf 105559156588555) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 1008911876090232890) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 138001058676774) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991349) (lf 1044936280029069354) (lf 991349) (lf 991349))) (node (node (lf 7527046286980775231620) (lf 10469851164) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135252682408086) (lf 7896161338824648720460) (lf 135252682408086) (lf 135252682408086)) (node (lf 8120967241) (lf 6051162634893771505672) (lf 8120967241) (lf 8120967241)) (lf 3162383)) (node (node (lf 2214780949) (lf 1008892085552283676) (lf 2214780949) (lf 2214780949)) (node (lf 55530505183301) (lf 126451354222682) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (lf 3260753)) (node (node (lf 4362346513) (lf 123159664394326) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 1130488178797658132) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080077512) (lf 828759098526138390) (lf 136355080077512) (lf 136355080077512)) (lf 1026906483658555403))) (node (node (node (lf 9463472261) (lf 112157702848523) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 1008923970718318650) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1130517867088445482) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 1071964475802632260) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 954848888547131420) (lf 1433735) (lf 1433735)) (node (lf 11584834534455803985946) (lf 1026932872743518284) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510321755) (lf 675614715594063880) (lf 6510321755) (lf 6510321755)) (lf 3178785)) (node (node (lf 50031738740763) (lf 11543642156) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377247941) (lf 137997837049864) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132901) (lf 8560054939110678544396) (lf 130307766132901) (lf 130307766132901)) (lf 3457381)) (node (node (lf 1017906985415508131) (lf 15301689444) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535388921869) (lf 1130496975025029142) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 765696601867157530) (lf 7315742797) (lf 7315742797)) (lf 13690830855))) (node (node (node (lf 1237127) (lf 123151745499143) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 8265105220901695832128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 138002266783818) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 8560226106682844512324) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 864776897476165660) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 1117009263874228308) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 747672309632122888) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 85837127663781805736280084) (lf 12885639232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4899528773) (lf 1130488177992351752) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 675621310113693716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 10847144907794593103878) (lf 1116987273641410604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1130507970409906202) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 936845484885409824) (lf 7584210991) (lf 7584210991)) (lf 1138794)))) (node (node (node (node (lf 286739) (lf 6040272907) (lf 286739) (lf 286739)) (node (lf 33538393350187) (lf 9150593961442522431532) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 138004682096672) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 828759099599880230) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 9329049706) (lf 42334217805837) (lf 42334217805837)) (node (lf 1343636) (lf 963880278936961096) (lf 1343636) (lf 1343636)) (node (lf 6510272597) (lf 138004682096710) (lf 6510272597) (lf 6510272597)) (lf 3350935)) (node (node (lf 10537312403) (lf 8265105201110486532124) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 1026938369899003990) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 8781695088973470040072) (lf 6510338081) (lf 6510338081)) (lf 3227975)) (node (node (lf 10671579287) (lf 125358016593996) (lf 10671579287) (lf 10671579287)) (node (lf 114912455598217) (lf 1130493675819008012) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 828747003898052630) (lf 62129454227529) (lf 62129454227529)) (lf 3441023))) (node (node (node (lf 1335443) (lf 105562176880704) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1116998268757737530) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 1130514568285077542) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 7084324429206577840156) (lf 385055) (lf 385055)) (node (lf 2039993) (lf 954875278705459276) (lf 2039993) (lf 2039993)) (node (lf 52233044189259) (lf 7453115184498247565320) (lf 52233044189259) (lf 52233044189259)) (lf 3293455)) (node (node (lf 270359) (lf 1035913683719208988) (lf 270359) (lf 270359)) (node (lf 97926681079912863791333380) (lf 1035951067114553440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 855760899175350284) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 1335331) (lf 15033172058) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1130496974890811412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 8781442895090918227990) (lf 61030076801099) (lf 61030076801099)) (lf 1116978478823964700))) (node (node (node (lf 10000375941) (lf 116557561544788) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 7114276922) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 101166881873968) (lf 6107586579) (lf 6107586579)) (node (lf 140754200477880) (lf 936859785516154954) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695919) (lf 1026906483658801180) (lf 1695919) (lf 1695919)) (node (lf 4362575917) (lf 1117004865827897420) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 738665108095631368) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 85232590957989897477251082) (lf 13690830906) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7822338331541218279556) (lf 137999716098084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040484) (lf 8560081960708442816524) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359083)) (node (node (lf 125905692565667) (lf 15435956326) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1130511268676403222) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 828753601236353050) (lf 7584194605) (lf 7584194605)) (lf 14227767307))) (node (node (node (lf 79174032212100) (lf 125353654517850) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681342992) (lf 1026926274868363328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990909030104334484) (lf 138004682702958) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986733119) (lf 1071984262045827142) (lf 7986733119) (lf 7986733119))) (node (node (lf 11879456905) (lf 900805693421453340) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702576) (lf 1035944469642133588) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 882806691161735176) (lf 6510338135) (lf 6510338135)) (lf 3359035)) (node (node (lf 86321998758028) (lf 12885770304) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729796874311) (lf 1130496974085505032) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 7674521155976508391444) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 864785693971841068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1130517866014703642) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902862) (lf 122058139484192) (lf 16040902862) (lf 16040902862)) (lf 16643981323)))) (node (node (node (node (lf 1106053) (lf 7114014731) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 94565517049900) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065200842) (lf 1130507971080994852) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13651122103079349665842) (lf 936849888703545382) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000834017453136398098442) (lf 105563585773596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16577454265) (lf 9150593976835685220424) (lf 16577454265) (lf 16577454265)) (node (lf 794711) (lf 1130525566220091472) (lf 794711) (lf 794711)) (lf 3178761)) (node (node (lf 14295474325) (lf 1008892084881145884) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 1117010363386036310) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 6272568601973985820684) (lf 141302345490641) (lf 141302345490641)) (lf 3195211)) (node (node (lf 14966579351) (lf 14227816532) (lf 14966579351) (lf 14966579351)) (node (lf 114362699776136) (lf 138001058463756) (lf 114362699776136) (lf 114362699776136)) (node (lf 128108608659657) (lf 855766396733489174) (lf 128108608659657) (lf 128108608659657)) (lf 94567060045835))) (node (node (node (lf 872488965) (lf 109960491647048) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 1117002666804314170) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 1130534359494672422) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 8781560002974881234992) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 774704903854850076) (lf 1187975) (lf 1187975)) (node (lf 34638710399019) (lf 963882477557563468) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232909840411) (lf 666607516339306504) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 172041) (lf 112161729380396) (lf 172041) (lf 172041)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 6272640659568023879692) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291)) (node (node (lf 3422904355) (lf 917594) (lf 3422904355) (lf 3422904355)) (node (lf 927853687049044106) (lf 137998641971220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 855766397270605846) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 475143))) (node (node (node (lf 13221666949) (lf 117656804606038) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 7517061178) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 138000521019440) (lf 14430134467) (lf 14430134467)) (node (lf 892989) (lf 1071978769453793374) (lf 892989) (lf 892989))) (node (node (lf 2214731789) (lf 1116978477548388380) (lf 2214731789) (lf 2214731789)) (node (lf 4362592315) (lf 8486466160781729382484) (lf 4362592315) (lf 4362592315)) (node (lf 6241820701) (lf 936823494652723208) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 85772310036618) (lf 15301640250) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412670172896167501956) (lf 16845283398) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 125905692565637) (lf 16643981424) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1130525562327777302) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 8191120065332397817882) (lf 15906676941) (lf 15906676941)) (lf 15301927012))) (node (node (node (lf 109960827576454) (lf 9329000538) (lf 109960827576454) (lf 109960827576454)) (node (lf 106114751783085) (lf 1008911876761583680) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054807) (lf 1130517868430622782) (lf 6376054807) (lf 6376054807)) (lf 210014640521278)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389105) (lf 1117009263874408532) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 1044936277747367944) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 120956816359564) (lf 116561655005256) (lf 120956816359564) (lf 120956816359564)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071984270166999206) (lf 7010456383720266088468) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3187075)) (node (node (lf 58827831894059) (lf 918828889500385324) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 137999715434528) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 999903577189629984) (lf 131407076245678) (lf 131407076245678)) (lf 963864887317676076)))) (node (node (node (node (lf 1597573) (lf 918839882200645643) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 918839882200645690) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 1130525563267301412) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 8781695105466144456742) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 10469720092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819161239) (lf 1035937872975020104) (lf 12819161239) (lf 12819161239)) (node (lf 8120967253) (lf 1130534363252768862) (lf 8120967253) (lf 8120967253)) (lf 3195149)) (node (node (lf 10256777031044682629126) (lf 85769423896604) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 123152819290202) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 7453160222693544607756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 4362346525) (lf 14227947604) (lf 4362346525) (lf 4362346525)) (node (lf 1044949476249731208) (lf 1130517865075179532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136355080093924) (lf 999881586956828694) (lf 136355080093924) (lf 136355080093924)) (lf 864776894657298439))) (node (node (node (lf 2483134469) (lf 112156226453515) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 963886874261880890) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 1130507971483648042) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 107764488126532) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302667) (lf 9150359765465805717532) (lf 1302667) (lf 1302667)) (node (lf 34638576115739) (lf 112157702963276) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765570287955624935450) (lf 6051207670890045292552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326235)) (node (node (lf 32437539397651) (lf 123156845821996) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840344261) (lf 126451354255462) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 7010528436916257636364) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795)) (node (node (lf 15235063971) (lf 15033253984) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1130534358286712852) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 8781505945485701529622) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 12885426187))) (node (node (node (lf 188423) (lf 117657073172566) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 7896161332227578953792) (lf 16040452267) (lf 16040452267)) (node (lf 6241820741) (lf 1130531061630828592) (lf 6241820741) (lf 6241820741)) (node (lf 2056429) (lf 8781695118660283990078) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 7896071240443822080028) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893935505438) (lf 1008922871206723668) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 738665110377365512) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 18143888236557) (lf 16643981370) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768226848774) (lf 138004682154094) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391780423) (lf 909804095509413900) (lf 65428391780423) (lf 65428391780423)) (lf 3408241)) (node (node (lf 1324083581831888902) (lf 963864884029112364) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121510062301381) (lf 1130494776270176282) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929895) (lf 1044936278955327514) (lf 62129856929895) (lf 62129856929895)) (lf 15436177510))) (node (node (node (lf 221195) (lf 123154631311456) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 1035933474928508992) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 138001863196740) (lf 52232641372183) (lf 52232641372183)) (lf 141303889002688)) (node (node (lf 10134659219) (lf 9150503880653881835548) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231119024) (lf 117654858448982) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 7674728314962298044424) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473729)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (node (lf 7047028805) (lf 1130517864806744072) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 936830091722489876) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 90068884532267569981440010) (lf 954857686519414828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 16845832224) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 1071971067906097184) (lf 62129856716849) (lf 62129856716849)) (lf 94565516541963))))) (node (node (node (node (node (lf 286725) (lf 112159514787898) (lf 286725) (lf 286725)) (node (lf 95668988559498) (lf 1008900880974168108) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 138002668584992) (lf 7449862223) (lf 7449862223)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965))) (node (node (lf 1400971) (lf 125351842578443) (lf 1400971) (lf 1400971)) (node (lf 1507492) (lf 9150539933640156676168) (lf 1507492) (lf 1507492)) (node (lf 135254360342678) (lf 138002668585030) (lf 135254360342678) (lf 135254360342678)) (lf 3252619)) (node (node (lf 14161240211) (lf 954848890426392604) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1008923971389489238) (lf 4765294659) (lf 4765294659)) (node (lf 6510338141) (lf 1044909887320539144) (lf 6510338141) (lf 6510338141)) (lf 3227973)) (node (node (lf 4228112407) (lf 116561923440716) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 1130485979237498892) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 999900282278887444) (lf 62129454243913) (lf 62129454243913)) (lf 3359103))) (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1026926274868150330) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901350691461298454544) (lf 1130507971215212582) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958565) (lf 1071957877793341482) (lf 958565) (lf 958565))) (node (node (lf 253969) (lf 10469900316) (lf 253969) (lf 253969)) (node (lf 135252279607446) (lf 954875277229064268) (lf 135252279607446) (lf 135252279607446)) (node (lf 794697) (lf 6272523563778688778248) (lf 794697) (lf 794697)) (lf 3211535)) (node (node (lf 1543675913) (lf 1008892085954936860) (lf 1543675913) (lf 1543675913)) (node (lf 55531042054213) (lf 7517061210) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 8191048000041778364428) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 6509830161) (lf 125358687682646) (lf 6509830161) (lf 6509830161)) (node (lf 58829979607107) (lf 137998641659924) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 7010555464011580047382) (lf 61030211084363) (lf 61030211084363)) (lf 85769020735499))) (node (node (node (lf 10000343173) (lf 1117004867103031372) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 123151745499194) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1130525563669954602) (lf 5839167571) (lf 5839167571)) (node (lf 141303956300009) (lf 114361557975110) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695879) (lf 963856087936090140) (lf 1695879) (lf 1695879)) (node (lf 4362575931) (lf 9150611993433217990732) (lf 4362575931) (lf 4362575931)) (node (lf 6241869909) (lf 7674521149379438624776) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 50031738707987) (lf 136350985551916) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311429) (lf 137998105485324) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 8781415867995595816972) (lf 128108474179749) (lf 128108474179749)) (lf 3506533)) (node (node (lf 1351717) (lf 15301738596) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 1130500273559961622) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742765) (lf 855768595756744730) (lf 7315742765) (lf 7315742765)) (lf 13691314252))) (node (node (node (lf 1368199) (lf 123151745499147) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 963875880487796800) (lf 1450033) (lf 1450033)) (node (lf 120960574963908) (lf 138002669437008) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754267504860) (lf 1071967769371164742) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 9731940489) (lf 864776897878818844) (lf 9731940489) (lf 9731940489)) (node (lf 35738356260913) (lf 8486511196778003169364) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 85837127663781805736280076) (lf 123158187999296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 137997836353544) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 6493929535256949604372) (lf 131407277777123) (lf 131407277777123)) (lf 3252619)) (node (node (lf 11745419427) (lf 7822284272944942678060) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898132676) (lf 1130511268944838682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 999895880608120864) (lf 7449960551) (lf 7449960551)) (lf 1106032)))) (node (node (node (node (lf 548883) (lf 9328869434) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130494776941264932) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 136348770959466) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12349374612) (lf 9150548940839411433544) (lf 12349374612) (lf 12349374612)) (node (lf 8120885333) (lf 1130517869235929162) (lf 8120885333) (lf 8120885333)) (lf 3449251)) (node (node (lf 117108525670547) (lf 8412679153700431380508) (lf 117108525670547) (lf 117108525670547)) (node (lf 5570617411) (lf 1026938370301657174) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 12819095707) (lf 13691076684) (lf 12819095707) (lf 12819095707)) (node (lf 128106595131529) (lf 1130494775330652172) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738633) (lf 7010456384819777716246) (lf 66527500738633) (lf 66527500738633)) (lf 3473791))) (node (node (node (lf 1597587) (lf 105560632983563) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 109957203165242) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1130517866820010022) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 7379472334386467536924) (lf 647199) (lf 647199)) (node (lf 16711688377) (lf 963882476483821644) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189211) (lf 5534689829625983565832) (lf 52233044189211) (lf 52233044189211)) (lf 3326223)) (node (node (lf 188425) (lf 11543199788) (lf 188425) (lf 188425)) (node (lf 112713432342723) (lf 123152819372128) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 909804095509102604) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 2617548835) (lf 15301640282) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 138001058529300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 936849887629803542) (lf 61030076801067) (lf 61030076801067)) (lf 11543085063))) (node (node (node (lf 11074117765) (lf 116555749425163) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 7516930106) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 138001058758704) (lf 14430150867) (lf 14430150867)) (node (lf 136905708339384) (lf 1044946176573243466) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7600842271574581133446) (lf 1035913683047759900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575901) (lf 963886874530332756) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 101164196823048) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 14227767354) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 137999850315814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 8781442889593360089100) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391851)) (node (node (lf 15369281699) (lf 136354877866086) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947084) (lf 137998776188950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 828755800259641370) (lf 7315693645) (lf 7315693645)) (lf 14362402902))) (node (node (node (lf 900799099506311300) (lf 126453166162010) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124826914795126800) (lf 105560633196608) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120960574849172) (lf 1130511271360757822) (lf 120960574849172) (lf 120960574849172)) (node (lf 7449862207) (lf 8781695125257353756746) (lf 7449862207) (lf 7449862207))) (node (node (lf 14026940553) (lf 7822338307344378200092) (lf 14026940553) (lf 14026940553)) (node (lf 1441187619047702560) (lf 1035944470044786772) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6376087639) (lf 101164197134344) (lf 6376087639) (lf 6376087639)) (lf 3391803)) (node (node (lf 120956816408724) (lf 12885819456) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 8191029990041315360788) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1130525562596212762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 127555697704992) (lf 16040902830) (lf 16040902830)) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 9329000506) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1116987273641803820) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 137999715713060) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 999900283486847014) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508055) (lf 8486529204579442917448) (lf 12416508055) (lf 12416508055)) (node (lf 8120885321) (lf 1130531063778312272) (lf 8120885321) (lf 8120885321)) (lf 3211529)) (node (node (lf 14295408773) (lf 1026906483659063324) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1026943867054456922) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 6493929530858903093260) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342667)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249731208) (lf 1130507969470382092) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 82468069965846) (lf 136904835915977) (lf 136904835915977)) (lf 105562176487435))) (node (node (node (lf 2483101701) (lf 1008916277022687304) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 112156226453562) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085524113) (lf 1130500274902138922) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 8781587024572645507120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 8486276978811053899804) (lf 1302673) (lf 1302673)) (node (lf 34638710399003) (lf 1008918473160212556) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 8559955857719852957704) (lf 50033349713947) (lf 50033349713947)) (lf 3162395)) (node (node (lf 270345) (lf 116559775957036) (lf 270345) (lf 270345)) (node (lf 125907840311491) (lf 125351842627684) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 828753600296828940) (lf 1876069) (lf 1876069)) (lf 3178845)) (node (node (lf 6644129827) (lf 16643981402) (lf 6644129827) (lf 6644129827)) (node (lf 113263389532298) (lf 1130514567077117972) (lf 113263389532298) (lf 113263389532298)) (node (lf 13355938164705535475754) (lf 7453340372176197894166) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1105978))) (node (node (node (lf 13221798021) (lf 117653784674315) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 9150485886046581620800) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (node (lf 761917) (lf 1071984267011932264) (lf 761917) (lf 761917))) (node (node (lf 3288473613) (lf 7379562406379015110684) (lf 3288473613) (lf 3288473613)) (node (lf 4362592287) (lf 963886875604074580) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1044909887320227848) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 86871821664394) (lf 15435874362) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687883331) (lf 138002266234954) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 999900281742016524) (lf 61029942616135) (lf 61029942616135)) (lf 3539307)) (node (node (lf 15369281669) (lf 864785690750566444) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1130534358420930582) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 828759098794573850) (lf 15906676909) (lf 15906676909)) (lf 15301959780))) (node (node (node (lf 109960827576452) (lf 9329049690) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 9150593972437638709312) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839052823) (lf 1130525565012131902) (lf 5839052823) (lf 5839052823)) (lf 17249018081)) (node (node (lf 1812127763) (lf 8486421093999130017820) (lf 1812127763) (lf 1812127763)) (node (lf 141300197744825) (lf 1008923970718351446) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025162959) (lf 8781505937789120135176) (lf 123710025162959) (lf 123710025162959)) (lf 3350935)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 74774642999304) (lf 5436416069) (lf 5436416069)) (node (lf 1108013067185963174) (lf 765693303332274196) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3219847)) (node (node (lf 90067113590792198824411146) (lf 9150503889449974857772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 137999849668640) (lf 5436465223) (lf 5436465223)) (node (lf 62129856946225) (lf 107756837699616) (lf 62129856946225) (lf 62129856946225)) (lf 1008900880973791243)))) (node (node (node (node (lf 1138823) (lf 954868679756480523) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 954868679756480570) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 1130534359360454692) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056403) (lf 828759099868315690) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 123155772080156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577257623) (lf 9150620998433449492552) (lf 16577257623) (lf 16577257623)) (node (lf 794709) (lf 1130534363923857512) (lf 794709) (lf 794709)) (lf 3244301)) (node (node (lf 14429642899) (lf 1116978477548650524) (lf 14429642899) (lf 14429642899)) (node (lf 1017928978064244931) (lf 1117015860944044122) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140752589668560) (lf 6272586616372495335436) (lf 140752589668560) (lf 140752589668560)) (lf 3178833)) (node (node (lf 6509830173) (lf 14227996756) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 1130525561656688652) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1044917583901622294) (lf 128108541542600) (lf 128108541542600)) (lf 954848888546885643))) (node (node (node (lf 4630618117) (lf 112159514902604) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 116555346772026) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1130511270018580522) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 909834889216999492) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 864776894657544220) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 1117004865827717196) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765561280206010400794) (lf 6493929528659879837704) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3375389)) (node (node (lf 50029725442067) (lf 125355869110316) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377215173) (lf 1117019159479009382) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 765688907164893196) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375461)) (node (node (lf 11476983971) (lf 15033303136) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1130488178931875862) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 882787995034877974) (lf 1941613) (lf 1941613)) (lf 12886040640))) (node (node (node (lf 319495) (lf 117656804786262) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8265096213702441074752) (lf 12819226791) (lf 12819226791)) (node (lf 5704818709) (lf 1130534360165761072) (lf 5704818709) (lf 5704818709)) (node (lf 2056413) (lf 936856480001867844) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 864776896402423836) (lf 5435957257) (lf 5435957257)) (node (lf 12953575599) (lf 1026937269984641108) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 6272640657369000624136) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 51129505521691) (lf 109964048269376) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217821735768159698950) (lf 1130480481410842632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 8191264172823892541452) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 10847144907794593103878) (lf 94564040261676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323589) (lf 1130496975293464602) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211051) (lf 101166210138144) (lf 7584211051) (lf 7584211051)) (lf 868359))) (node (node (node (lf 352267) (lf 123152819290123) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 105560633327680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631447) (lf 1130517868833275972) (lf 122609976631447) (lf 122609976631447)) (lf 3162371)) (node (node (lf 10403094675) (lf 7896161312436369653788) (lf 10403094675) (lf 10403094675)) (node (lf 140750441922744) (lf 117655261102166) (lf 140750441922744) (lf 140750441922744)) (node (lf 123160269340830) (lf 8191237149027105013768) (lf 123160269340830) (lf 123160269340830)) (lf 3522881)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (node (lf 4899512329) (lf 1130525561388253192) (lf 4899512329) (lf 4899512329)) (node (lf 62129454243941) (lf 1044916484389994516) (lf 62129454243941) (lf 62129454243941)) (lf 3441021)) (node (node (lf 96218878664867) (lf 9150539918246993887276) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 138001460477984) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 1071984262045827104) (lf 62129454063665) (lf 62129454063665)) (lf 94567329038380))))) (node (node (node (node (node (lf 548869) (lf 117653516009483) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 94565114265644) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 138003608223776) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 8781695104366632828964) (lf 958563) (lf 958563))) (node (node (lf 1663115) (lf 125353654616164) (lf 1663115) (lf 1663115)) (node (lf 1507476) (lf 8265105225299742343240) (lf 1507476) (lf 1507476)) (node (lf 135254830145686) (lf 138003608223814) (lf 135254830145686) (lf 135254830145686)) (lf 3293443)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1008923971792142422) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051153) (lf 8191291192222633558024) (lf 53332690051153) (lf 53332690051153)) (lf 3162439)) (node (node (lf 6375596055) (lf 13690945612) (lf 6375596055) (lf 6375596055)) (node (lf 7047028745) (lf 1130488178260787212) (lf 7047028745) (lf 7047028745)) (node (lf 66527500755017) (lf 693636808134836246) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 1335435) (lf 1026926274868150283) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 105560230330426) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461164236816) (lf 1130511269750145062) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958549) (lf 8781505956480817807402) (lf 958549) (lf 958549))) (node (node (lf 385041) (lf 136349911810076) (lf 385041) (lf 385041)) (node (lf 135252682260630) (lf 8265096220299510841420) (lf 135252682260630) (lf 135252682260630)) (node (lf 991329) (lf 7231754255613330292744) (lf 991329) (lf 991329)) (lf 3244303)) (node (node (lf 188437) (lf 9150593952646429409308) (lf 188437) (lf 188437)) (node (lf 55531042086981) (lf 136347495776346) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 8781343810401557757964) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 6510092321) (lf 14362214486) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 1130493676355878932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 7453277321781414592534) (lf 61030211084331) (lf 61030211084331)) (lf 85769423388683))) (node (node (node (lf 11074084997) (lf 1035944471856726100) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 125351037190202) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1130531061228175402) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477928) (lf 127555697705030) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1433759) (lf 85767947239452) (lf 1433759) (lf 1433759)) (node (lf 4094124077) (lf 112157703094348) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 8191029983444245594120) (lf 6241869901) (lf 6241869901)) (lf 3178789)) (node (node (lf 85231410240267290920763402) (lf 12885426234) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 137998776573974) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 828759097855049740) (lf 130307497435301) (lf 130307497435301)) (lf 3359079)) (node (node (lf 1315075282931302404) (lf 136354743648356) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 42336231399437) (lf 138001058545686) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 999883785980084250) (lf 7584194661) (lf 7584194661)) (lf 13691347020))) (node (node (node (lf 1122313) (lf 123154631229530) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 9150548936441364922432) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960574963860) (lf 138003608961118) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986864223) (lf 999913472794427462) (lf 7986864223) (lf 7986864223))) (node (node (lf 11879456909) (lf 9150449837458353291292) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 1008922872280514644) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 792708305905909768) (lf 53332690034775) (lf 53332690034775)) (lf 3260721)) (node (node (lf 85837127663780156267462668) (lf 125357211287616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 7010438369321756573716) (lf 128108608643239) (lf 128108608643239)) (lf 3375481)) (node (node (lf 15503515811) (lf 864785692495446060) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 137999044624410) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 1044931877552914464) (lf 7449960527) (lf 7449960527)) (lf 1138800)))) (node (node (node (node (lf 548899) (lf 123151745236999) (lf 548899) (lf 548899)) (node (lf 33538124898341) (lf 1026915280557473836) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 101166210400294) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 94568469331996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308711) (lf 1117002666804461640) (lf 12819308711) (lf 12819308711)) (node (lf 712789) (lf 1130525565817438282) (lf 712789) (lf 712789)) (lf 3482023)) (node (node (lf 14295408787) (lf 963856089278496796) (lf 14295408787) (lf 14295408787)) (node (lf 5570650179) (lf 9150611998930776129622) (lf 5570650179) (lf 5570650179)) (node (lf 6510223393) (lf 6272559594774731063308) (lf 6510223393) (lf 6510223393)) (lf 3293511)) (node (node (lf 14966579355) (lf 136353133035596) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035209) (lf 1130496974353940492) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 792716001010778134) (lf 66528037642313) (lf 66528037642313)) (lf 3506559))) (node (node (node (lf 1597603) (lf 918844284475113544) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 1035937872303685690) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 1130525563401519142) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 8191210149419573297200) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 7527046286976412385308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 8265105227498765598796) (lf 16711688377) (lf 16711688377)) (node (lf 51133398212635) (lf 666607513789169672) (lf 51133398212635) (lf 51133398212635)) (lf 3227927)) (node (node (lf 2214764553) (lf 105564659515436) (lf 2214764553) (lf 2214764553)) (node (lf 117111478853827) (lf 1117015860944175200) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1044912086343483404) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 2885984291) (lf 15435874394) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532354) (lf 1130507970007253012) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030076604459) (lf 999900282413105174) (lf 61030076604459) (lf 61030076604459)) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 116557561593940) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 126450951569466) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130507971886301232) (lf 14295916739) (lf 14295916739)) (node (lf 140754200363192) (lf 1044949475108126800) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1187857) (lf 85769020981276) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 8265105231896812109908) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 882780298318970888) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 711654513434574986) (lf 737338) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670170696942895236) (lf 138000118751274) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 882806691430170636) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441003)) (node (node (lf 11611185285) (lf 917610) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939107644646129676) (lf 1130514567211335702) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 7453250302382673575962) (lf 7315693613) (lf 7315693613)) (lf 1138778))) (node (node (node (lf 900799099506311300) (lf 7114276871) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91882494649641645491191824) (lf 1116998268757950528) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 138001460543550) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 8781695128555888640080) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14027202705) (lf 7896125283639350624284) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047604256) (lf 116555749605460) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376087631) (lf 936849886690279432) (lf 6376087631) (lf 6376087631)) (lf 3473723)) (node (node (lf 120956816408716) (lf 136352327729216) (lf 120956816408716) (lf 120956816408716)) (node (lf 7047028807) (lf 138001058430984) (lf 7047028807) (lf 7047028807)) (node (lf 1108016365787996386) (lf 8559964871516177481748) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3473785)) (node (node (lf 58827831877675) (lf 918828888023990316) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898083468) (lf 1130531060154433562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040706222) (lf 130854232637472) (lf 16040706222) (lf 16040706222)) (lf 94561892663307)))) (node (node (node (node (lf 1204357) (lf 7516667915) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 1116987273641852972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 1130514568150859812) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 1071957877524906022) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 112160655638556) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577405095) (lf 1026930673720262728) (lf 16577405095) (lf 16577405095)) (node (lf 712777) (lf 1130534362313244752) (lf 712777) (lf 712777)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 1035913683048022044) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1035951066443415642) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095056) (lf 828744804203675660) (lf 123709958095056) (lf 123709958095056)) (lf 3375437)) (node (node (lf 999903581552459926) (lf 125358553464916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127556839309448) (lf 137998105100300) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835899593) (lf 909809593067241494) (lf 136904835899593) (lf 136904835899593)) (lf 10469212171))) (node (node (node (lf 4630585349) (lf 109960491778120) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 1035940071326974010) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322191048) (lf 101166479220778) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130775) (lf 8781695110963702595632) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 774704904928591900) (lf 1433745) (lf 1433745)) (node (lf 33539064422427) (lf 1035940071327088716) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625001034) (lf 5682272789415183171592) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3195163)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1117018059967381604) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 7453232280287582666764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277151)) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 112163810721930) (lf 1130517865612050452) (lf 112163810721930) (lf 112163810721930)) (node (lf 13355938164705535279146) (lf 8191210135125922136086) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1138746))) (node (node (node (lf 1105927) (lf 1008923970718318603) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 918839883140268096) (lf 11745452199) (lf 11745452199)) (node (lf 963886882651390098) (lf 1130517867491098672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711431637323710524) (lf 1071961172301365310) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5435957261) (lf 7527136358968959959068) (lf 5435957261) (lf 5435957261)) (node (lf 4228341807) (lf 963886876006727764) (lf 4228341807) (lf 4228341807)) (node (lf 105180088500219139439820828) (lf 6272631650169745866760) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3195179)) (node (node (lf 1286173) (lf 868410) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 138002668888144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 1044936278015803404) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 1026915284114751620) (lf 900814488306401324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 137999044313114) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 909828290133966874) (lf 15906480301) (lf 15906480301)) (lf 15436144742))) (node (node (node (lf 1138699) (lf 136348770959450) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 9150611986836148224064) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 1130531062570352702) (lf 52232641470535) (lf 52232641470535)) (lf 17249018049)) (node (node (lf 3422773267) (lf 918820093004709916) (lf 3422773267) (lf 3422773267)) (node (lf 141300197695665) (lf 1026938369496268886) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025162911) (lf 882780298453483528) (lf 123710025162911) (lf 123710025162911)) (lf 3408193)) (node (node (lf 2214846491) (lf 13422510152) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 137997836664840) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 855765297221861396) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375485)) (node (node (lf 90068884478223274941366282) (lf 954857685043019820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 138000118136864) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 127550328717344) (lf 62129856913489) (lf 62129856913489)) (lf 94565113888779)))) (node (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 963875879145439290) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1130496976098770982) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 8560081977201117233194) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 125354795368476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 104465954029718) (lf 1117002666804592712) (lf 104465954029718) (lf 104465954029718)) (node (lf 696393) (lf 5534653800828964536328) (lf 696393) (lf 696393)) (lf 3260685)) (node (node (lf 14429708439) (lf 8412724189696705167388) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 1117018059967332442) (lf 1613893) (lf 1613893)) (node (lf 140752589652176) (lf 828747003226963980) (lf 140752589652176) (lf 140752589652176)) (lf 3211601)) (node (node (lf 53328528777233) (lf 136353669906516) (lf 53328528777233) (lf 53328528777233)) (node (lf 50032947060803) (lf 1130534357749841932) (lf 50032947060803) (lf 50032947060803)) (node (lf 1117020816129425608) (lf 1071939182068498454) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 963856087935844363))) (node (node (node (lf 4630683653) (lf 1008918476045942860) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1117009263874179130) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 138000118366250) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023639) (lf 936856486981271620) (lf 2023639) (lf 2023639))) (node (node (lf 1695883) (lf 900805692213379100) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 1008918473831350348) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287405265141786) (lf 828744803935240200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490077)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 1117019159479058534) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 7453250294686092181516) (lf 128108474425509) (lf 128108474425509)) (lf 3391845)) (node (node (lf 15235080355) (lf 136354475212896) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 137998775877654) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194667) (lf 936831191234428950) (lf 7584194667) (lf 7584194667)) (lf 13422878792))) (node (node (node (lf 581639) (lf 117655261069323) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 9150539929242110165056) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 138001461477438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105581) (lf 999906875724578884) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 8265006121918684200988) (lf 3288604689) (lf 3288604689)) (node (lf 12953575583) (lf 116555346821204) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 828753600028393480) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 15944730714125) (lf 112163071557696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 65427854647335) (lf 8781559983183671934988) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)) (node (node (lf 1324114368157466630) (lf 1035922479140782124) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724033677) (lf 1130500273828397082) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 1044926379994693664) (lf 7584211047) (lf 7584211047)) (lf 1106026))) (node (node (node (lf 614411) (lf 123154631360608) (lf 614411) (lf 614411)) (node (lf 105564995960976) (lf 1116998268758130752) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830145746) (lf 1130525565414785092) (lf 135254830145746) (lf 135254830145746)) (lf 3187075)) (node (node (lf 14161191059) (lf 954848888949997596) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922736) (lf 1117010363385856086) (lf 140750441922736) (lf 140750441922736)) (node (lf 123160269275294) (lf 8560172030501967134728) (lf 123160269275294) (lf 123160269275294)) (lf 3547567)) (node (node (lf 2080595991) (lf 13422641224) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 828753600833699860) (lf 66527500755045) (lf 66527500755045)) (lf 3473789)) (node (node (lf 783720904639398026) (lf 8265105209906579554348) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 138001863180320) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510992464) (lf 828753601907441700) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286731) (lf 9060433978) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 94565516918828) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 138004279394336) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 828755801064947750) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 7517061131) (lf 1155085) (lf 1155085)) (node (lf 12349374612) (lf 8412679177889687191624) (lf 12349374612) (lf 12349374612)) (node (lf 1108007568553951382) (lf 138004279394374) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163)) (node (node (lf 5704491029) (lf 963856088204754972) (lf 5704491029) (lf 5704491029)) (node (lf 5570601027) (lf 9150593984532266614870) (lf 5570601027) (lf 5570601027)) (node (lf 6510338129) (lf 8560226073697495678984) (lf 6510338129) (lf 6510338129)) (lf 3211591)) (node (node (lf 6375858207) (lf 123158993305676) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 137998104789004) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 6493947550754970746902) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 105560632983610) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 137999849930790) (lf 114912858317001) (lf 114912858317001)) (node (lf 991351) (lf 936849889374634032) (lf 991351) (lf 991351))) (node (node (lf 253959) (lf 774704901707366428) (lf 253959) (lf 253959)) (node (lf 1581241) (lf 954875278302806092) (lf 1581241) (lf 1581241)) (node (lf 991305) (lf 630578719320277000) (lf 991305) (lf 991305)) (lf 3260687)) (node (node (lf 2214780937) (lf 1035913683316555804) (lf 2214780937) (lf 2214780937)) (node (lf 97926090784102505085681668) (lf 136347495825498) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 765688905285763084) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 87046201075363972919820304) (lf 136353804124246) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 1130494775867523092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 8191147084731138834454) (lf 59930564976683) (lf 59930564976683)) (lf 85771236016156))) (node (node (node (lf 13221568645) (lf 116555346771979) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 126450683035706) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315186360) (lf 130854232637510) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695903) (lf 1008892084880883740) (lf 1695903) (lf 1695903)) (node (lf 4094124061) (lf 1117004865827848268) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8559964864919107715080) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 13422362682) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172896167502018) (lf 16845283360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040516) (lf 7453277316283856453644) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457383)) (node (node (lf 11611185315) (lf 15435907174) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162629) (lf 1130507970141470742) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 1044919782924877850) (lf 7584194637) (lf 7584194637)) (lf 14228185172))) (node (node (node (lf 9740205138888510980100) (lf 125351037190155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446929) (lf 1008911876090445888) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112082825364) (lf 138004280049768) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986864191) (lf 1044949469739221062) (lf 7986864191) (lf 7986864191))) (node (node (lf 14026940557) (lf 7896107269240841109532) (lf 14026940557) (lf 14026940557)) (node (lf 35738221944865) (lf 9150593983432754987092) (lf 35738221944865) (lf 35738221944865)) (node (lf 6510338139) (lf 8191147077034557440008) (lf 6510338139) (lf 6510338139)) (lf 3309873)) (node (node (lf 86322065875085) (lf 126456722931776) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436416071) (lf 1130494775062216712) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 675621312663830548) (lf 131407277777063) (lf 131407277777063)) (lf 3408249)) (node (node (lf 15503581351) (lf 864785693569187884) (lf 15503581351) (lf 15503581351)) (node (lf 8707800064226900869260) (lf 1130514567479771162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 1071953475719790624) (lf 7449960495) (lf 7449960495)) (lf 16644104312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7114014727) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130500274499485732) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 10469457948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308695) (lf 8412724213885960978504) (lf 12819308695) (lf 12819308695)) (node (lf 8120967255) (lf 1130534361910591562) (lf 8120967255) (lf 8120967255)) (lf 3383707)) (node (node (lf 10537312389) (lf 963856089681149980) (lf 10537312389) (lf 10537312389)) (node (lf 6644392003) (lf 117655261233238) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212113) (lf 7010429357724455305228) (lf 123710025212113) (lf 123710025212113)) (lf 3342663)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (node (lf 127557309112516) (lf 1130500272888872972) (lf 127557309112516) (lf 127557309112516)) (node (lf 136904835916005) (lf 101165136347158) (lf 136904835916005) (lf 136904835916005)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 963880280748900424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 109958679560250) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724066449) (lf 1130531060959739942) (lf 114912724066449) (lf 114912724066449)) (node (lf 974935) (lf 882802288686039088) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 7822194192156302082076) (lf 1187979) (lf 1187979)) (node (lf 34638710399027) (lf 8412679180088710447180) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909905995) (lf 7231790284410349322248) (lf 52232909905995) (lf 52232909905995)) (lf 3277079)) (node (node (lf 270357) (lf 109962706092076) (lf 270357) (lf 270357)) (node (lf 125907571876035) (lf 1035953266137808996) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 8560027917512914272268) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 2886000675) (lf 868442) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 1130511268542185492) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 1044936278686892054) (lf 58830516477995) (lf 58830516477995)) (lf 11543863340))) (node (node (node (lf 11074183301) (lf 117653784674311) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 126451354222650) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130511270421233712) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 1044957171689521246) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 85769423634460) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 74771488571400) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 86871888846986) (lf 15033172026) (lf 86871888846986) (lf 86871888846986)) (node (lf 8412670172895966150788) (lf 138001460928574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070777794724) (lf 909828289194442764) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3457387)) (node (node (lf 15369347237) (lf 16643981418) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1130517865746268182) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7674611231267590848538) (lf 7315497005) (lf 7315497005)) (lf 15033491552))) (node (node (node (lf 109960357789828) (lf 7114276875) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333678096) (lf 8412724209487914467392) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376054855) (lf 1130514569895690302) (lf 6376054855) (lf 6376054855)) (lf 210014640652350)) (node (node (lf 1204243) (lf 918820091930968092) (lf 1204243) (lf 1204243)) (node (lf 1441187618913386528) (lf 1117009263874359380) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087583) (lf 999900281473581064) (lf 6376087583) (lf 6376087583)) (lf 3522875)) (node (node (lf 990878240020267148) (lf 112163608428616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899528713) (lf 1130507969201946632) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266394278) (lf 6272586620770541846548) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 32438747488291) (lf 918828889097732140) (lf 32438747488291) (lf 32438747488291)) (node (lf 1695823) (lf 1130534358689366042) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 936853181466918944) (lf 131407076245678) (lf 131407076245678)) (lf 94567328596012)))) (node (node (node (node (lf 1335429) (lf 136348770959418) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 900825483422728250) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 1130517866685792292) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 936839987327451174) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 116558702215196) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405079) (lf 9150611991234194735176) (lf 16577405079) (lf 16577405079)) (node (lf 991319) (lf 1071978764957499486) (lf 991319) (lf 991319)) (lf 3178765)) (node (node (lf 1237015) (lf 85769021243420) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 123152416637018) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668572) (lf 7010438364923710062604) (lf 140752589668572) (lf 140752589668572)) (lf 3457357)) (node (node (lf 4362346527) (lf 126458065109076) (lf 4362346527) (lf 4362346527)) (node (lf 127557309112456) (lf 1130514566540247052) (lf 127557309112456) (lf 127557309112456)) (node (lf 1117020816129425608) (lf 936831191234117654) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10470121500))) (node (node (node (lf 1409392645) (lf 109960491827272) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 112157300195386) (lf 1433647) (lf 1433647)) (node (lf 8265082710607389065360) (lf 138001058709546) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 1044939579503476798) (lf 2040055) (lf 2040055))) (node (node (lf 1695889) (lf 774704905331245084) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 112157300310092) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765570287955625000986) (lf 675614713043927048) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277083)) (node (node (lf 50029859676187) (lf 11543461932) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747322053) (lf 1117018059967430756) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 828755799320117260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (node (lf 113263322349706) (lf 1130525562193559572) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355929156955920744490) (lf 8560145016600784257046) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 12886007872))) (node (node (node (lf 73735) (lf 1035945568885194763) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 8265060184905422045248) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 8191291221909447508030) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 7822284264148849655836) (lf 2214731785) (lf 2214731785)) (node (lf 4228341791) (lf 9150548947436481200212) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 7231862342004387381256) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 18143888236565) (lf 917562) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 138003608412254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 7453340366678639755276) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 1368103) (lf 954857684640153644) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1130493676758532122) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 999900282681540634) (lf 1957999) (lf 1957999)) (lf 15435874315))) (node (node (node (lf 106507) (lf 123152416636939) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 1035933474525855808) (lf 105564995961004) (lf 105564995961004)) (node (lf 65427317907527) (lf 1130534361105285182) (lf 65427317907527) (lf 65427317907527)) (lf 17248821441)) (node (node (lf 5570256915) (lf 918820093407363100) (lf 5570256915) (lf 5570256915)) (node (lf 106115624272048) (lf 1035945568885227606) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340878) (lf 7453367386077380771848) (lf 123160269340878) (lf 123160269340878)) (lf 3440961)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 1130514566271811592) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 81368558338068) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391869)) (node (node (lf 90068884532267570048622602) (lf 954857686116761644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 138000520839200) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 1044949469739221024) (lf 62129856913457) (lf 62129856913457)) (lf 94567328989228)))) (node (node (node (node (lf 1335431) (lf 963875879145439243) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 105559156588602) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901283135817486237712) (lf 1130500274633703462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 137455464104146) (lf 101166478835754) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 7527046286980976582794) (lf 126454307012636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135252682408102) (lf 1117002666804641864) (lf 135252682408102) (lf 135252682408102)) (node (lf 991317) (lf 630578716770140168) (lf 991317) (lf 991317)) (lf 3326221)) (node (node (lf 963857191810515078) (lf 8486511165991677591580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 46734412161093) (lf 126450951569498) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 7010456379322219577356) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 53330676293661) (lf 14362034262) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1130485979774369812) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093896) (lf 828753600967917590) (lf 136355080093896) (lf 136355080093896)) (lf 85767946993675))) (node (node (node (lf 4630814725) (lf 112157300195339) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 117653784674362) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229187940496) (lf 1130514568553513002) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 1044942878038360132) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 918820090991296540) (lf 1302663) (lf 1302663)) (node (lf 11584834534455804051498) (lf 1026932872340865100) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 50029859659795) (lf 11543593004) (lf 50029859659795) (lf 50029859659795)) (node (lf 125907571875973) (lf 136347495825514) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 8191120057635816423436) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162635) (lf 1130494776001740822) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742821) (lf 999881586957139990) (lf 7315742821) (lf 7315742821)) (lf 13422911560))) (node (node (node (lf 1122439) (lf 1117010364392734806) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 963875879414054976) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 16845832262) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 1044942872669372484) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 8412580074508629049372) (lf 5436088337) (lf 5436088337)) (node (lf 105565935485086) (lf 116555749474388) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832803997) (lf 7231871349203642138632) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 18143888187405) (lf 116561118134336) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 1130485978969063432) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 5682272796012252938260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 1324114368627269638) (lf 94565114003500) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 130306155323533) (lf 138001058578458) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 909820588183601184) (lf 7584211023) (lf 7584211023)) (lf 868363))) (node (node (node (lf 1155211) (lf 125351439925259) (lf 1155211) (lf 1155211)) (node (lf 105564995944592) (lf 9150503904843137646664) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060220809366) (lf 1130534361507938372) (lf 122060220809366) (lf 122060220809366)) (lf 3195139)) (node (node (lf 10403111059) (lf 8412670146501176623132) (lf 10403111059) (lf 10403111059)) (node (lf 140750441873584) (lf 8412724221582542372950) (lf 140750441873584) (lf 140750441873584)) (node (lf 122609909481630) (lf 936823494653034504) (lf 122609909481630) (lf 122609909481630)) (lf 3178821)) (node (node (lf 4228112411) (lf 13422690376) (lf 4228112411) (lf 4228112411)) (node (lf 7047094345) (lf 1130534357481406472) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 7453250299084138692628) (lf 57731273498697) (lf 57731273498697)) (lf 3506557)) (node (node (lf 95669055742090) (lf 963864885371519020) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989319) (lf 16844898336) (lf 6375989319) (lf 6375989319)) (node (lf 13577312605488510992432) (lf 8560054952304818077732) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 105557411708935))))))
set_option maxRecDepth 524288 in
private def p31423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30cc7b2c25704053d8e2008c509ec316b418484b107553d3e07780f31e3e2f6a5d5c28d04b6018c32b82ff05be0a640598bc517f23d3c090806900862eaa7afc9cd03da255a750c0451d411b9e07083f70dcd09b613680ac9e9b3d341fb8b78974b01a4021804517493d7613486e38d321dcc3714f5b808601a253cca7b0bc629e27acc47917893d5e4b485db12d53d5603180689ea71ab47a8c7630d493d3e5b6812717f13d3611f8f3916f21b9e05685f904db1aa413686870dcd3d2e2d689cc9e933d1c5f5818517753d1e0be818117a13d1600283569e8716b44d74f4180f201ec5ed4f3981c203645bc4f2f88f2046235bc7550d6d3bce32b80b31de53c8e0f685e312a53c3649f85e312793ba60dd82029dcf3b9c359cf0d0d653b961708ec08d673b9460d8c310356016c359807f1e5e3ba47918c5b04a20874623807b04823ce47a082df05e2076436687631e4a1a9406583ef01593d0677486b3043a311c120807b00b6064c64c8ef91e7f02b479ec6a51e771a0c3668f089e731acc6048f2f01ae2dfc0208ea69e473b9460d8c3103561acc03f8ee90cb2098c1178257040600a478f8bef00f23c8c78e80dd18113cde23e811e9e47095c359807f0406007c79783ef1df2032c0c98c989e3b08ec02d8f0b815a1a9434186cd03b13b963598ee90442089c6238c5b00f608e477281730326063c64c8bd318123be402c80dd015a1a9434186cd1dce3c246184ee598123c2c0608ee51e3a2dfa772c1271dc93c76359804b1e5e01a2760c2691d820762785c6b31dd2089c0258f2f0cae0b7c17f8f231d4e2dfa359c6b301723c2a359cee91e6a302432c86b304663c2c0c78bd3024e048478e4f0b9dd23cd41288f0a9e3b2ee45bf804f1d8d3c2e78e82de8d672e747748f3518120344785825100ee081410d8203183600a401680391e3e2fbc0ac808b0d2e19f43598f3705be031c0c9818f076e32645e98c8f01e612c40a34f379dd23c7479ac659046208d404182571e613cbe7748659015e02cc05a82df04e63cbc1188f33846a3cc60db82029e5f3ba405980b505be09cc62d82e1016e02bc10286570126039c07183b3192a302417f8b7f191e3c2c146805700fa30c411d8efe9d330ee41eb83d3191231fc64a805d07e60c0c1af8f2b1932102c27e84ff0a0211b474c4f2d8ee21c12795c3f300ba060405686a10d4a19f4341871b0e12107427283549e531dcc3514ee99dd231a277ac6571de93c060568f010d813c9e040814e9dfb3bf40ac807f17393c96309806100c60a8a791c28f1e43049c5e94f1f83163baa774cee901823c7a774c2a71dd23c3c623865b05be02cc05c818b04ea316c103820b18362e74140804b02d6026278fc28f17a63ba47878c47016a094462d82070416306c5ce828100962ee4034812316fd3c761788c689e1f020c7874f1b87a60eca75ac0851d693c6616186549e2f01040344f158f0e3c4e3bc874a9e231b3c05686870d513c3e12b81fe9e1b3024785c17302ea05dc5f78bd31e0f020478340a78152029c784c1af03b13b967728bd29e0f03fc0a94f0584d23c0e05686e11e031dc43504eff81c209a4370867d0d4202b41f98c889dfb05540ab815917722e7477dc04901313be61ff8c8880df017c0374ef780c6096c0da81e88eb717fc346c68d0eb53bd605a80e91de70bfc16f4ef18cb2186402280470a993bbe0238e8e9dd33b947744eed8cb6186c19d84629dd702040a94ee98c36184c5e98483126a11cc6444e738c4e39ca773c28d18d13b961478c689dc7031c16f4ee1866e3b7e26e84629dbb06f430f4edb827a0582347c7650d1e1e0c76cc6270ce13b5e31b82a90c913b5631b867505561922769ceb9005d3b460db804b03a93b362258ecc9d9f112c26f8ecd82221192393c76b0e4d1cae39587850d751a2e02781d4887f1e143954307805200ac29842678caa1dd43bd868f0d161cac3a2873f096a14d429b860b060e00fc2b081ab087d068613381a105dd112612a81fc887f11142248327001e1bfc3b8867a886b10d405b843e9d97151c33084629d93005401583489d8f017c762c0e900d11936339864c9d870dfc683836d19fd3b0636487710dc13afe05980b709f90dfe1bf83671a051abe3aa86ae9d7b02f4061802e9d77195439f876b0ef53ae60dc861e9d6f02145bd8eb588160eda759c63509ed3ac620780ca9d5f03f422a4ead89b20fa2755c6150c3a1202754c6330c953a9e02f80689d4b03e408a4ea389b20fb2750c05f071a01b274fc5d50cc53a762d0859b0c66192432b861e9d37017c1c5806c9d330d5420e8e978e0a12163b8871a88ff121430b847e9d2b195c32d851c9d271444287866289f72ddc2588b7a875f021418883ae89ef13ec06384f69d23101c27e4e8f80be03ac1c4806a875f0f3c20283ae9d1b195417487770ef21bd2745c1d3039600ba744c4e10cc53a1e262839f0b823a1625a86550e563a0e3c287749d0309640ff4e7f8c42190429b8e7d8ece1cf63bc873c842b13142e782150caa1b7c3ae877c9cf7175473cc4d90cc539de262839f097539d62158433019539ce320866f0eca2b963c2878295ab2b54572848b16092b56247849915a9238e47182c30596233a471c8e3058e289a738c44d089e00ba737ce6f0b862732737c1cf128118062e482650c01) (ReplayFast.packedGroup 6 0x3e4e03f80e5044e3e4a37bc7690ded40660e182888db706ec12a82028d0b1b6c00787370d093c667838f18a02f2f443358bd2a02b190432a87670ef21dda809c015008240460b881509e033c040d3500f8eaa1a9a805d00b201b2ef40998b5ea01704ac0948b629f5b02cc05f8f5a9e33031c0c68bd10cd63ba62f68bd29747189c320493f9f5a307a3b4c76b0ed11f6e5f08f07178d17ce4aa86570be60b3c16889690e4b0a9c17d45f38fc2196c2f9872517aa3c1c77d818b1e3e053c5de8ba3002a05c43ee8fb502462d8a392c1290be61c94097828f17763bec5cf4725978a1ba67838bde8ce31de439245f397c22fec7838bc70be61f74093812116de2eb40748f5a8be72fec5f08f07178e195c17e8c4d12d217cc1028ff31872082c3388b928be7313417380dd17c23c1c5e381770cb224fc2f982310ce33fbc0908bac8be72f8478389550fc2184c0f582c10be631dc12c8ee9054917ce37786fd0f1e1cc437487850eea26bc2f9840307fa19c430584bc8be708fc49f8b4f12aa26bc3ef87db015a3c0c35085f30ee23c6434b84c7098a22844c58091012e2e4a804c3b718dd401e1018c3893cf277c16889e6a00b2fbc801c66b17d540061788bde9fff07e436b87630d9a3ff67ba8ffb8aa217a27fcc62f09d219c27fbcfab18dd3fd663783fd18ed3fce040820103fe00a40628eea9fe315f473f4f0783123c1a7f7c08101f6059c0a84fed824e048c5d14feb84be3fa620485ec8f571eac773893f0bb625027f3cefb05093c365ed85ad17cd3bd60598ef4926b01147ed44fb89f62d823d5cf0f1fce184c12f8f0d126a0a8c7838f411e9e0b7c170892b126e1eac2f683ef081a102420784ef1e0a03846488c8b09622fa2277c14109de2faa49ac25f1e1a0a6449a8fe5881e17b249ac9370c26186c2438fe512693f9e78686130c36063c0c9848718ca24dc27589349fcb13ac6324fe38812032a7a7c23904763072797c059188630f47a781851e5d3f86184800e9fbf038c7c54f0d9e1a098c7d68fdf126e196c32b8409081e1464146893909ce30b27efcf0d04c63eb47eec25f0bd93bee07d8f1e974302cc05c8efa97033f745d08b8102ae2e125d0c15f02b22e827eecba317aa05745c34fdb80be01a405b85ec9f9b0fbc2f64f0d9e1a097c7e68fd9818e17b27e6cf0d04be3f327ebcc0102ee2f327d3cfa7177605d45de4fd582e62fd40ba817717b63c1c5e04f0d9dce075c30c86130aee3c32373c2630dcd3e960568f290da91b9e7738bab0c32184c37385771faa01040228f351e1e3c34606cc0d1f4a2e327eac6e700be01a405980b51f9b0a9c16f4fcb890613fa78ec40107ee0fbc7d58f448dcf1b9c7738fad051e3f2c78e840116e93c767738fad051e1b9c7e580dd1e3a2da403d8fc69e3b020c12b8203005206a478f8f1d00f22d827e5c0dd1f96020c12b81ff04063cd400f8029005a3c7c7e68fc500f2049c5dd4fcd87de0fdc1fe8403076e322c64680e70326032a7e5cfcd1f963f4e2008fce9fa3049c5e64fcf824e2f2a7e6c07b1f913f2e06e8fc71f93049c5e04fc780b608fc79f46e79f5a016c773823f1756186430986e71f5215dc5ff84010ab61f5c4e38fc50bb62fd47918f029f8b020c12b820303523c727e1c3b31f560ee4018808c9f8306bc2ad81e09f7f016c78481df0ab630f27dec7630d993036109820b18191b9e02f805b047e3ef403480b3016a038c07582df1e6a2e1c60182e11e1e01dc373820b17e93ef632d8015008201140218f1f1e6a2e1c0b68bf117462f540ae821311193eee3b186949f5b0a3c7d64fb98b5a30a27dac0e300d13eb65d58bbf00b23b9c7db823f1f5a3074041825703fe080c1028f35002e007c0148bf31e3e03740bb8bd900f2049c7818b670bf217dc071806d18560e346174fad97562efc7d68ee7047e2fcc06e807b02ee3edc7a9812702422d9c5d3805f008601a405980b71f693ede2008c269ea701640568f5302313ed67da8c269f5b03bc0798fac9f6b11b423c84ff18593ece07080ac9f631e143744faf8aaa156c6434fad9e3e2f627d5c08507662e541e98c829673154c59c4fa981ba03645b14a7794ee177453c426b8bba09aa7d3c17702fa2f527d2c20717113e8e614855b19011b8e371808e9f431dcc34c4f039e0609aa7cfcbd91f3b156c5f24e838c221954741875e9f3719c47ccc6551d061e0a7cbcae50e753e560738f93809602627c8c6cb0ee61b527a8cf510d993e3e0ba8159015a02347c6c6a10ee21a5a7c5c07f008202627c4c5db149924a65908a4f027a24a27c3c06100d63e1632d8041008605ba33ec0310d0e019c0ed8691001a19f438283569e37101478d4f4587fa100464046898e1e02b434486aa8d0f1b24367867d0d0e1a443868f448d071a0c7c1c6a501593ce679c823f1e822f6c61e8c4116d210042fc8b21149e05047c0c0ad0d421a9433e86830d221c247a2cf4500cd3dfe05683570d4a3df63b187089ef708840ff4f7980b601746134f7780f608fc7bb83f70bf22ce45908a4f03da09ac370867d0d421b240568f7502822f627bbcc2b19063dd420086cf0d0e1c341ab8359061211b4645840b09fd3dd60d781da9ee731447b8c55b1edf0c241ad4f1b80fe3c6a7b6c30908f20d6a7b5c55b06ad3da601482029ecf016c0ec8f090352)) (q (ReplayFast.packedGroup 6 0x2eac32b82fd04da22dc815900b1eae09ac63482931e413d5e78c826b20563d040b980570bbe3c1245bc0c7018a17b413288b71eae31da45bc265128a099406380c50bda3c64135902b1eae40da136c65704d6031c06285ed17560bf4815826d116e289c53d81ed188e30e47fbc66b188606447e448b7a0560b947af8c3884db09ac81580c7018a17b45d5900b0cae0bf478c817300ae196c32c826d05ca3fdc5f0808702b205b411888b684db3d041368a2714f6179481b8c769fef031c1728c7720e60fdc1fe84011fed41ce78c826b20563d040b980571e053d167a28c8907f2323a833cc7303222f1a829c6a1015940fe78d8c6ea07b0b9415d89d2a017417c11e8c3884d7031c06285ed04d53f4e7a08bdb1f3b06bc5a24ef987fe2f9253bc2bb14850c3e1ff8c6c84d70c3c0c7826b061b0c34124824b18450c36618824718ed09ae805830f031e3f4c78c8173018a02e402b826b18622fbc6048c7719323be403c80ad0d421dc4362830d188e080c0ff81a9036e081460d840380660712186cf1917de01e40b980571df202b435187730daa1ad406380b301720aec0d781f3040a3bf40a28149001600042588c8f07660edc64483b906223e3c63f8b9d06ca3c6c7958c9484d7402c187818f1fa63c641358c2d18e62fac1868c430576100c2008c8488070c3462181af1e322fac03c8173018e02e402b80ad0d461a943b987630daa1c240fc85ad191a0edc64283010622156c8298c7c861b3c645f5807902e6031c06280b900ae080c01681a9076e32341fe8b450ab63212135d00b061e063c7ce830d14ee41cc135818f0cd6401a135c40302e6015c03c80ad0d421dc4370818f168a19ac06280b9187231340ff820504d529de187818f1e3219ac5f0430d8cae0c3c0c78f9d05fa100c78c817300f60c345ec8be117aa2f740d782e514ed3e76201900b1e3205cc06380b900ae40f42f98bd91f3a3d0478680ad076e1a947cf8be506020c443b18be30e12414a7cecf1902e6031405c8057040640c40d48b8500ee3e745a2503d861e063c81e866b17f540f6201900b02e6015c03c80ad061a1a843b88697061e063c3358079018a02e461c81ff206208148338b928ccb19ac61c430d8806402c0b9805700f202b435287630d9a1c2435187730e221b5435a86a10ee21a5c187818f018e02e418683b3076e0ee418086650622104c78d903d20fa40fc5ca81591f8541f603c8c25171600d40ac808ca07f015c7e0503d80ae2fcc5ff8bfd1ed7156c82946658172031c187818f080605cc02b8079015a1a8c3b986b50daa1c4418683b706021a943b187090cca2fcc6018bff06d63daa332c30f0172031c0c7840302e6015c03c80ad0d461dcc35a86d50e220c341d983b90d421dc438d866b18e231b4285836b08390c3603c840302e63ba43358c23200e2d3c63784b10b5a29240fa83a907560ad415e866506193ba67748bfaa0170c3c0c78fd31e32031406b80d9019e036c5ea8bfb180a30245fb8b87180640c478d8bf51dd3300415d85ad09622922187cfd320163c640b980c500ae2eec5df8bd100f241f481e830f178241bc5e9824920fe2d1406c80cf207e2f0a5a2cf1103b50c3e80580c7018a3ba48058bbf04823f4c5e8903d20fa3c645dd8079168a05cc02b9081179a12c42d68a490cca0ad415e8bbd01ae02b435187730d6a1b5438881f507520eac186c5cf00160c341878e8302b6051a840cf19177601e40b980c70172015c1db8bcb06020c442ad8bc906ca0d5c38487630d4a02b406b8bbc9fa7402c0c88bbf03262f1c5de80c7018a3ba483e8f19177601e412380d702e6015c84086cf0e6e1aa47e980aca103091c0ec507f8ab62f2a83ec0c5017206a40d78203178141ee2008bfea0f316b461c4a778492015c06c80ad0d421a943b887630dc21b3413781db0bb2154453b507783262fea805c11700ca402a83ac1af057608140f950738cd6308a838c2bb05b141be063906d818a17b2803c0c5017206a40d79006a0d711b428084f6a0cf00c483350698aa217c2833c1590115419662390291835418e2f88c5aa0c3196c30986570c3601ec03b807d17ea2e3461f8c3d1e3611e424385191882142c42a505f848608e4626505d848631b282dc5ad191941661258c46a0af0b941375055824e3002829c36506ad41462a881e8a09f142c211504d85c209f281dc0c7018a159c2f84f199e32063481d904b824e3012822c4031df140ee81d812720893d467a881dea08b031c0629044a077062c81d50498cd6311a823c7550de1411633585ed1811410e05980c504f93c66783818b178e031478c504185c2081413a503fa0622e0a81ec3ff179540ee0938bfaa0730fec0564f29801e02b4794867e9e6303e41424c0f981e30cc0418f30a06f40dc5f75029836e40a281bc2bb188d40d61db8c528e071d8c38150338de61c3a818c07f043a07fa817c2530bd93e367c680ac890b02b421184850d4140b661982bb189940ae04186daa053020c10d8200a04f035c0678bf717e23e4c5c350259f761a6a811c18b2043094416f501f80f607ca807d00f01592e8e3108ba2829f020432d824f04ea02cc072814f203b3bac07d8170a0370b0c16882e89fdb093410146eb8ef21baa5cfceeb01f63c1c7f68b9f025a2ef234fc6f30d3d089e072822704e9) (ReplayFast.packedGroup 6 0x326423c8bd297fb2e6c78d8c9097e32e7478d8c948d0b3f3c647430598e631c45c984b1207d09ae6218b8d188212c478d8c3e814b04e406b826b014a0a345fc40a58272035c0678b8701b6300c78d8c0104d640ac5fa906f181216b45fd80a505760c145248bfd073a0f7451b40a58272035c0678b8701b6300c78d8c0104d640ac5fa906f181216b406c80a51e323d0432d861317f63ba415d8c0503222ef40798685204e2fc4826816a8d0b015c01981ad0d0a07e2847c2bb0295420e6448bff1e8a0fdc0ac8faaa0ef0a3461b5073a05630da82dc66b20b541766048c771dfa0aec102814b001207ca7fbd09d18713f3e3358c8c9f93131c15d85ad096212cc1d181f703f20e9c5ab8667059a423a7b0cbd109622f3262ccc89178b19ac6424b83a0ba40ac61e4195a0b241ca09cc195032204e437fcfcf17fd065637f826b1e320654146813918bd1bfe09c818f20de3214636866b191104e678c826b20563d040b9805720de420c09c8bef17b63fdc12280ac82731bfc837826b205604e45c18a4918b2064c61c8c77178a16b46374c5982722e0c5248f6120de3c640ca8ee71743176c525413982723d8437f908320de3c64135902b1e8205cc02b8b8318b202b483b86130c36121c0ca8ba11dcd31667b086ff1e3209ac8158f4102e61a8c3b986b5028e03cc62c8bc697073d8437f908320de3c64135902b1e8205cc02b8b83015a3f2483bc19320e730e41228c769f9309ac8158f19032a3b9c1228bc99f922fd25c1c6ff1706138c0c99077024e419a5c1cf6104d63c640ca828d17f2049c7b0908304d6031c06280bf01722f442588bcd076e2e0c1888bc89ec31bfc841906f1e3209ac8158f4102e6015c08b818f20ce30e463b8245015a1a8c3b98711178a3d846374bc59e3209ac8158f41210605cc02b86ff20de31dc61c8245015a031c06280bf017209b61db8b83062231aa09cc13904d92e861228bc1188611e42f38af884db09b40c7826b116f0a345fc8127178909b60aa86ff210641bc1368f1904d640ac7a0817300ae30e463b8bfb048a055c0ac80ad175a2e4c3518f9317421dcc60882050cfe1b5445b46ffa10641bc78c826b20563d040b9805720b202b437f8ff6a02f3d04839814b01e6405a839d037057641ca84ed073188d413614082a09fef420c837826b1e32031c06280bf0172422c1db8b8306222f8a37fc26b205641bc7fb86ff1e3209ac8158f41210605cc02b906f20b202b435187730daa1ad413680b3018a0aec0a2800903e6081413c4baf87720eca37fcf1904d640ac7a0908302e6015c8379059015a1a8c3b986d50d6a09b405980c5017e02e40aa904d0dfe2e0484a82bb2126052c00480f103e62ebc102804d013142565fa815717511bfe8268f1904d640ac7a0908302e6015c8379059015a1a8c3b986d50d6a1bfc15d814b001207cc10290948dff055437f8f1904d640ac7a0908302e6015c8379059015a1a843b8871b016602e46208bf506d605645c6804901360ee40cd841ca1370ee420e504d84d640ac78c8f4120de4164841817300ae02b409e826d0d4e1d54378826b205641640b980b3018a413237fc26b205641bc37f8ff79fee311a84cc36500cd1bfe83786ff21160aec78c826b20563d04841817300ae416405686a70eaa1bc413680b3018a40ac82c904da09a0b6284bc0b3018a09e284acf1904d640ac7a0908302e6015c8379059015a1a9c3aa86f104da02cc062827505c20b62849c057015a1a9c3aa86f10d4a1d8c38486a30ee61b541b2830306ae15440f481a9208307cc82082d8a123005c0f4508f836606c42e78e82a11b11e45e6508b84d640ac78c90898be63c345f75087972e2e7425890858b5a0eaa7fbc26b20563fdc5fa50598486416237fd08320de3c64135902b1e8205cc06380c5017e02e402b83b3076e0f3c78d83b90dfe311c61d824b170602b237fc301003200ac841906f1e3209ac8158f4102e6031405f8057048602b437f8b830cd631fa5c1c6a50ec61c24180802d00ae0d9482883568dff3c64135902b1e82420c0b98057048602b435087710dfe1a5c32d816d17062ff45c3803506ca0c9c0468457022a2e025c1c24321063c64135902b1e82015c5c1819117d631f48428b9a9707090c8418f1904d640ac7a08057024e2f245c18bbb210b00d47c75083a0de10041ff8c9903223c867908c08a1030edc61f507f8a161212831d077180940ee1468c6498b30a345e2426d84da3164626818f20fe2fda62cc26d018e031462c8f630bda316a45ec159117931661368c5918a140d61668e828747090c15d800b001a052c1d181f898b33c64135902b1e8209b4619824302e6015c05686a50ec61c2406380b9207631641b8906306ae0c041849034a0c7031c06285510aa6418a81dc26d04d640ec62d8bf70cd6315c0c8907f824e2f0a83ec66b18ad09b606380c50bda09b2804c3711f03015c7c0426d84da302402b8f1904d609b45d5902b20162fec7a0817320122fd42d6907b015a1a943b1870920f6031c05c80570bc630041db8bff06020c441ab836517f940262f9900917e941ce3358c42a0130aec4aa4f5788f23d4a45bc26b205630e478c8f41018e02e402b8033035a003c0fa83010b5a4022136c26b175609b41728c5d04d60a4c0938bc684db09ac06380c50bda))) (q (q (ReplayFast.packedGroup 6 0x15c05686a10ee21a5c33586d69fff00c40474fe197322e2c5ca836b1f77156c7c046d7810a01e40528c4703fe080c102802d036e0ed460d83b91d3200cc0478b9c83df12c404f9045030201e464781ef0dae30fc7dd8c6f04b609447ff8fe09f7712c404f81388daf07bc04f84b11f7507be04f84b1191e07bc61f8245208a060403c80570dae02b47ffc0d718011b5e04f84b1191e07bc61f82450d4a1d8c366813918de04fc36b8c2883df027c2588c8f208a060403c81ef01b2033c6299031172d3f866148fc718a53eee64782570cd631ba36bc2991fc107be02b80830db6080c61481a904923e8c5a2413f80ae3c2209cc66b191d027e03c805703de027c09f8085081a429c1db8c8518860c4463e803506ca04e46488f1b1736033c856823704a6097462b8c2d041606bc0f980671f761b5a09cc07900ae036c1f985ed046e097c639817f027104fe04f81ef00f2015c646813f081242f411b825304ba097c12c8c57185a31cc62180d9035e05fc86083a11ffd430620490bf80ae414285ecfe9027d42ce06c83f9201104fe04f8c8d00f2015c64880db07e204fc064823704ba097c12c8c2d18e6310c0d7817f20a104fe09f85ec8cf70fc402b83090cf53cfe02b867b86d60d5a09fc09f191a324405e8c8506120dac85e8c73027e310c33d8f3f1e8d3bce78484ed0d0d19ee1b5809f191a0c241f880570cf642ca60cc2f118c919ee64683f101b601e402b87090ec61a940568241185a0a6460281271ec104fe64880db00f2015c36d8203185a06a40db8c190066019c34887710cf6003c09f813b1de542f604f8c8506d60c2405e83f101b601e402b817f061e310c12190bb815a1a943b1870921670d5c276c5510bd50c3e02b86db040630b40db82471e32306204fc30f0826027c12c825d04a608dc06480bb0962060403c90b307663c6c1e783b7060242c485b80570bd2154485c84ed184d42e602b83ff0d0642d285bc0d9019e2e3a85ac0570e121b341ab83651eea3092858c18100f2015c1358c3d1876033c01883ff216142ce12c825d04a608dc0648057187e314c61480d909d9428e1048e829f3b03641ff8557201113b60d785e90aa213b45a2430f813e097c11b80c9017612c41878c6d18de31c41d983b707720c04826430f813e09741298237019202ec258818100f20c3c85183b3076e0ee418083111ff63e72858c365027304e40564f9d830201e47ce8c55190631ec06c83ff21570d947c04f9d830201e402b80db07ea41347ce8c26a147015c6458c2901b60fd40d790519ff62d1204fcfe90bda07bc04f84b10cb6184c32b861b081a320485584871ec211e427385191481027e7f4809e8d03020c101801f2145027e856830f04864144258818103de01e402b8f61191603cc06d83f5015a1a8435186a50ee21dcc3b1871b0d6a1b5438481450bda322c1fa80db017a030c05b8c8106d63cac04f81f2861f12c40c08079061e1a04042840d00420eda828cfe920a142be5cb82312153082c81e50a38cb2020c0ff8203019606dc854505180c207bc3408243215a17b403c84b11916036c0c0805707ea02b435287630e121a8c3b986d50d6a1a843b8871b00c2029405e80b719020dac79581f3013e0514077800b20970d5481fc46d023d3cae02b81a9001a06bc1ab90511851027e0aa865b0cb208147958099013e01341f14f2b99160fd45cb808909ce1072340c4b1030201e418790a7207e30f2187cc8b07ea409c64041ef83de0c3c8258bd0861f04f40a0807900ae1a047958413214608dc129825f04b20c1461c830f189a033c018820b1f1a022a82ac02101953cae34080790cb6196482a8085081a0ecc1db83b906020c441f68087214608dc12f83051e5631b2851d0ad20a9420610387aaa0ab12c40f78fe1a0aa3d82340c4b10576428c00f801b004203040618203210107be0a1814103de1a046398f3f851e3192779cc9100f20fc47798c4304823cfa779cc9107e20e6c03c81350cb619647e28c5720622e6c1f4816d07822252340c0790576310c04186db04b2429c1018c2d191a06a40db8247183200cc3408fe919211a0602b80db07e202b435187730cfe3f8464241ef80c2428c0f78c6d04be42ba0f7c061214612c40a1813d028201e402b83ff1de642c420984091fd60c1463780cf006202141d983b707720c04046869b0d321d8c3b986810d46003c0f780aca16312c403090a30cb619648558085081a0ecc1db83b906020c441f68087215e08dc12f904d060942be25890ab215b10342f64ef39de6102484f8fdd18713bce03080a50cb619648558085081a0ecc85383b718720c4412f828f07da032c0728ef2a15731bc1478c60a14712c415d90a3187a429c64050a981ce08d2853c08304b2080c016840d076d42962a88b44a1470aec0a0903f87fe12c403c8057207e104c204909f187e2fd413580850766035c01883b91f1e428611b85eca13f1024845c2590bd940fe1ff84b100f2029432d8659204e021420683b3076e0ee4016830106220fb4043903f209a09ac12c8202a09b01e4795c0db06d63caa81fc237047a032c10180e51865409e02b8c01187e322c06b80830db60964101836b185206dc1238c151e3302b401981398d4a3eec03340a5818a031c78c8139019e036c0528b8517d23c6c2f6908a9dd3) (ReplayFast.packedGroup 6 0x30fc60e8c3d21af029402b83090ab60d6c33d846d1882101c27f50d5813e2ff46478f45188e020c36d82cf061a05fc03c8057015a1a8435287710ec61a443848f7b1911434e2368f529ef70c241b78083014a015c1aa806708da00c401984ff173a306c0648f7aa0cb1a943b186cd188e020c36d8c31059e0c3402b9065035607625fec40f17fa434612e85ec97fb07bc8658bfd219f43346408c3d07e2427c64150cd87f20fcc61f909f1915432e11e8247183d2ff6207817f00f2015c05686a50ec61c243668bfd187a42e4864c25920d142e602b8c27187a020c12c9027840606a40ed4bfd814a103c27f846d00ae09ac18484ef86de0d52135cc3f213e409a0f7c40f205d027e04f81ef09de32141358bfd18fa31cc7e48fc799323f1c122840100f2015c0d78f818ab62d1263ecbfd00f205fc15d8c7c97fb033c06d8bfc98fb32641228c7d190a10040428057015a1a843b886972172315c7c090c719223c6c20290b71735431e2fc85e314a142e663e8c99190a10041228057015a1a843b886a50ec61c2436690b900c61a8c3b986d50e36029412786d71922431c79f855103d206a42f181f8a18f09140428301001a0ed40fc83b90bb6107a85ccc99048a321402b8fc1185909ae04f81ef193213bc6428401010a01e462186db185a09242ad826b217231cc0bf90c684d707bc62184ef01b209ac1268c56a18f31f47c08c8498fb32141b2836b18fa0ebc64844ef83de13bc06b8c04a187177452850bd985a326430c8613190a40ee2bb90318ab62932595c24d206113be04f81ef193232341fe8b2b18e642e462185ad09de3f1e81d8c2c89df027c0f78c992172310c03c81351832315c7e384ef12a93066052825118320b7a85cc07900ae020c36d8257185a080c12481a903b21b3c39b86a9015a3f260ba8c049657027c0f78c9907fa01e402b817f049602b435187730d6a1b543888b2b2056310c2d682bb1f9207e40048144965707bc616809f1932015c5958c84a15716a47414b2b87fa01e40bf824b0d0702b435287630d9a156c0ef4421840a08040d481d8873b3ffc045839d060b04ec00741ef813e02940f78421165642ac34180d7019e036c182825b1fc22eaa341c421013e07bc59590ab18ee09140429045030201e402b80ad0d421a943b887630d2e1c6c38490bd17563134636868318e242e418250b7841642da85ec09f208a01e40c0842103de2cac8558c77048a015c05686a50ec61c2435087710e36029412786d7218e42f285ac08500ae0dac84d85d92169426e1b5808500ae426a85ecc71051a318a85ac423083e13941dc835506020ed2855c18100f242ac12790c32156093c85e50aba16a090c85590bd8cd642f284dcf3f06b20c04272909b076942f6822824300ae02b435287630e121a843b8871b0d2e322462d8683010a2fc464a90b98416101485bcbaf1ffd42ae33580a50dae411402b80ad0d4a1d8c38486a10ee21c6c644868319293dae05b827c965707bc04f8b2b21563dac06c80cf01b60c1412890b69ed7027c0f78421165642ac63b808501920edc1888301046e41140c0807900ae02b435287630e123dac12890c92172156c49f4f6b813e31dc02b8c6d18463dac63550ab810a03241db8311060208dc822818100f2015c85580ad216b033c06d866b17e142ae33586a50ec61c248228057191231fc1b284eb06a92cae0f780a51656035c06c80db216e3f8636b8c029657108404f8fe118ee09140f79045030201e402b80ad0d421a943b887630e3642f459590c8927f24fc6104b2b8d9a1c241228085014a139c34190ab075e10141d983b700420c0406590b50862178c2ee8b2aa19331dc6138fc718a142f604f904500f206042108fe118ee091402b80ad0d4a1d8c36687090d421dc438d81ef014a1b5c85e90c7814a1a0c862cc6d21830b7c1788c5ea17b42ac64150b1814a24a6611892905bd1b5e04286d6a157091402b8fc118553f8604f81ef0842060403c82bb0cd63f8282ac31101ca0fb27f0cfe1019e036c5f84fe1986206bc1218085208a015c05686a10d461a943b887730ec61a4438d86d50e1207cc7f08c5b2132082c1888b9d07ae0ed27f0cc89010a41140528683192a1b5e20280ed20aa0eda341c05706d6021427584e706aa107418083b90769108636b8421205630e414c8bc88843027c36b8c7703de0214822818100f21a0c21080c9046e095c12683b718da308c62683110ab603648558c6a88431a0c04f86d718ee07bc052826b08420c3411f824905be307c494c2f1184110860428203005a0ed41dc83b7080a07fc10286130c3215dc822818100f2015c05686a10ee21a5c38d8fff1fc2025c273904d12521084615855b190541362ed85dd1f1204f44934c779dce31da341c6d703de027c822818100f2015c6238c1d18720924826826b0d0642f2826c09f188e30741248c3d03de021406483b3076e0ee41808311209a42c285ec6ad1e5e2f041478c368daf07bc36b80c9046e42f412690c12187036406d90b7a16e3c6c62a50c1813e07bc04283b7062241140c0807900ae02b435087710d2219ac84cc057191231fc01a9098a17b027c82446d783de027c13586d720564122135c085014a033406c80cf01b609ac101801f0196101462a903117311b5e04f82cf061a07bc822818100f2)) (q (ReplayFast.packedGroup 6 0x40c20efcc8b192a16b40ef455d97ea2cac5c344ef97322cac62043298276036c06780d9013e101c3718c8b18aa2e645958c4104cf0aec2d6895483671ad436a87110365077e30c8613207630aa09dc09f014a077c12182bb0aba102c27e813b09de099c7e190d11f0217946444267810a027c20583b7062231e45a880a509fa140418083b307720e6c0f584e300f204d432d8659184e233c2eb902f18a2099c7d58087041608c45ff816d02b2229a133c1af006a015c1bb80670d221a4c34a87710ee61d8c36486d30e021c7c0ed81f903e60c9c19484250a4a170c10484c30af6099a467c40b026a196c30c8613191215dc1fb8fab010e420c0b6904d119d13be09d809f0aba102c0ef82bb048610041f984ef21a222f6042840b076e0c4405284fd07660aec0f582cf0cae19648178c7b1e3610b411882fd117a0dbc51789d504ca285a45ec65b026a05b46278b8f17ee0d9445e4c7b8486015c6158c7b006a0d9403386910ee21b2478444ef810a027c20583b70622029427e83b300f204d432d8c7f1d322fc464a8365085a30240b688bc8277027c052855d081613f428084ff08da02141db831106020ecc1dc81df048605fc03c8057015a1a8435287710ec61a5c38d870909de31e401a813b184e3f0c628906b1f56082c047506b86ee10727e1c085076e0c4401083b30cb2093c36b80cb01ca3a8a09dc55d010a027c20583b70622029427e83b307720c0427f846d03be090c03c817f00ae02b435087710e361a943b1870909de31e401a86a30ee619fc34b8501035e003c09d8fc307021072277c05709dd15762ae8e851902077c2ae8e8505760e841f78f81204b40bc7a24f81859e195c6288bff05fa3cae1728a249d0b0fe40998c008abb077c121817f00f2015c05686a30ee61ad436a87110aba3a140d98c809d0b157404f86c5191243447424e87849e17b2742c09f0d8a077c121807902fe309c0d790bf1911304e02b90a48d8b103c644455d83be090c03c817f00ae02b435287630e121a8c3b987110daa1ad415d809f09c602942ae81b316a61b1427f846d06de0d545a4c6d50d6a01e4005800d061605140fc81f3098e0b342d28e848d8b077c121807902fe015c05686a30ee61ad436a87110aba06cc5a986c500c61a943b187090d421dc438d82bb013e138c064840719160dac79581f903e608145a48c53218e08242fc8357083e0c2c7434b49816e032413c4b438a02108a0d9c2bb048605fc03c84b3095a0e8c2d683a703f2204c0fb83b90b9e00240d681b303620814333814502aa0b340448e8316862d2402580a08d8b15742eb81df048601e40bf8057015a1a8c3b987110daa1ad415d86190c2615dc3628b4b9f46293e7c48a4e8d8b175c30986190aee0aec121817f00f212cc25683a30b5a0e9c0fc8a4d03ee173c00481af036606c42ac8145169640d22aec09f0aba1b146478bfd881e4342362c1df048601e40bf8057015a1a943b187090d461dcc36a86b5013e02941d18c130d8915760ef824300f205fc02b80ad0d4a1d8c36686a30ee61b5415d809f09c62ff461481af03f207cc7ba85c30a4a16c42ae874b8e961de4612c7870cd91b1603181df048601e40bf8057015a1a943b187090d461dcc36a86b50d421dc438d82bb013e02941d186c506d619ec21083550aa20ee41cf83c108da424440981f709fe081405b840f013a2e725fec1df048601e40bf8057015a1a943b187090d461dcc36a86b50d421dc438d82bb013e0e8c36280a500ae0dac2108355073e11b40fc84ff035e103c61846c5814a015c36286e3880e103c64a442180ae0dac1aa906b0839077e0bf809f00f2077c042840b07660edc1dc802d0622108446990a704060804126820517fa32246288c7907ee00d47d586e31f012ff620083f318fe2fc484c8035204a023a469c08508160edc18880a509fa0ecc16781350cb6195c61e8c3b08020fcc1b28c4718823c6c856842d171a05b41298bf505fa056461982e511a51086052840b09fe11b404283b706220c0401682cf00ae2ff436d90a704060c3412680ad0d421a943b887630d221c2484c8c250842309a612c05706aa0d6c1b2855b18492ff62058085076e0c0402b8c3d21ba1c243b186a5015a08dc856905883bf027c5fe8f4521aa092c0bf809f00f2015c05686a10d4a1dc43b1871b0e12077c8158c3f187a436e18490db21bb029402b86c4a1b70c248158057080e31041b590d98cf60d5423684f70a02177421141dfa1aa092c0bf809f21b2022c0ef817f00f2309c1258057015a108604186a50ec61b3435087710dc2092c02b8c5108423e06125826905ca2ffa0efc24b00f205fc02b80ad0d4a1d8c3668c1518523e8c0ef4c1580f2015c05686a50ec61c240528309073a100c609c0c90d8b13fc23684ee8807020c35087710d8a07fc1018205035206dc2018c0a873b0c240418057015a1a943b18709014a156c1ad846d09fe0324101830583522d12045c08300f2015c056824d20522cac0ff8203040a06a40458c810d461dcc33f86a10ee21a5c03c805718262e54019839c811701e402b80ad0d461dcc33f86a10ee21a5c1828033171230a45c5830901152e2602b8f80860b1a8c3b9867f0d421dc434b807900ae30545c483090062022e182808aa1b3092c03c817f00ae02b435287630e12) (ReplayFast.packedGroup 6 0x32406180bd07e601e405280570d3e11b45a180ad0486091c6168c1d08f2080c5df8029023d1a7e206817f019202f41b583f300f2015c5f880ad0486091c1358c1d06122cac0ff83551716081438783c10d3e3ffa5f8c0570d461a943b987630d6a1c2404f83549687103406483f30d461a943b987630d6a1c2404f84ed1e7d2756061813b823e05fc06480bd00f200a407780f90406052c0a382bb2129027e0bf803100f2002c184814b057609aa018c0a5013e04ec01880cd01ae036406780db17f62fdc5c3825105be01fc60182f1080e2752018c031138f04cc5ff48ab9fba31da391c14112ad156630c86130ab23142045ce9509f900c609d803101162eac1d6c13317f5022e018808b0276027c03c80570c32184c1d68c770aee100446783290e121d8c35280ad02ea05045f9869b8ab6293a1d6c36f011600c41d690a10d360fe404f80a509fa04ec09a865b0cb217b405d825f04b231c46268c6f18723c6c1d98b93046205b45fd842d02b2082c455469b86de027c052808b09fe11b403c80570d3602b435086a50ee21d8c348870906aa1aae00280668d3704ec0ba85ed04be2fea1d6c031013e029404584fd0a0213fc236813b00f2015c1f9836b075a40ac8688c77175630e462682450bf2108c38f87230ec61bcc38486ab06b202b40a090c6875b0dac1f98031013e029404584fd0a0213fc236813b00f2015c5178c7706521a6c0a080ad0e020eb234dc6130c3215dc34d89c6945f0dac1f980570bda08dc12f82591872308c0d7869306aa0c041848a3718dd1a4e38687370d9e3fec0ed4031813e029404584fd09fe04ec03c80570c26186c0188fc31d0e31dc7a28955048a29440568a2f0d2631ba528c13502ea3e9c14c8bfa945f0c24127806308da029402b865b0cae1a943b1870906b615440f480250d2a03b428e4955a05613fc309861b18721a4e14c848283ef15444aa4031811604ec04f8079014a015c8178c77080207dc51788cf0e121d8c35280ad02ea00c46008bfb026f09447f040318276022c8178c77080201e405281f7145e015c04f88cf0e121d8c35280ad026e05040ba87050ee21a5c09a865b07361a4c2ae8087006202341cf816d1199233e20080a509fe11b402b88cf06020c2451b8fa306de0d6251bc085076d28be11b824504920c3416f8c1d18560bc404180ed13ab3c9406548cf880243720fbc13b011640bc63b8401013e029427e850109fe11b403c805706d607dc1d688cf0ab6275412280ad02ea2fca467c0570116027c05284ff08da13f4280813b205e31dc1b581f7075a100430986190aee01e446789c693ab3e8c2ad8085076e30740168fec938f10047c4895586b23a5c21143ad88021a8435287710ec61c6c384841d06aa0d641dc8301075a3e8a0fbc36b0276022c8178c770802184c30c8577013e029427e850109fe11b403c805706120d5438287090ee21d8c38d86a5084607dc467c141015a08dc12490b083ef1774527408b8276027c30c8613081e31dc0458c6d0da607dc6288bab0ab317e42bb83bf9392178c4e641f7814a032409d90c5011704ec04f840f18ee101c30c8613011631c40fb8bab185615dc2ad89c70bb627220fbc0a5019204ec04f8407011631c416f82f118c5022e09d809f081e31dc20583ef09c601e402b836b011609140fb88cf175631bc5a78c4d095a16b42fc8a5102820ad405686a10d4a1dc43b1871b0e12107c33d83bf0ab23e6a467c09f081e101c0fb813b18ee022c122836b08160fbc03c813500ae18643098577119e16b438080ad02822552467c0a500ae314c7d18f768e031a943b187090d421dc438d836b00ae0c2433d83550ab611b460f84f70bf22d0a0fbc13b013e102c38081f718de0a3463041f7919e04ec04f840f18ee022c12280b7019201e42d681f712ab430c52641f78aa219ec38382790ee6081436a81f6919f1c0404f840b0276233c637829912533f4460048cf87de01e409d809f081e31dc045824500ae050405686a50ec61c2435087710e360dac18490d88e0304ec04f808b081603240528701119e31bc16f82f118c1233e04f840f0c2618642bb813b18ee032405285ad149a156c49447018276027c2078c77011609141f780c900f2015c0a080ad0d4a1d8c3668fc12161022e09d808b0e0240ac5d58c388e03027c207840701160dac09d8c7708160fbc06480bd026a1864309857700ca07fc10286990282293c34dc55b218e307a34cc32900f2015c60a8c530bf23c0a194c23f0492307a032c05700ca30cc60e855b1e71022e09d808b205641dc61c408b8276027c2078c770816101c1f7807900ae1864309857706522d2c34c808b1656307412490d71faa1a22045c08b02ea2e1a34cc65b0cb2021c1e083e9146e178c51a43298276027c1f780c900f202940a0813d0d320ca40458b2b18720b7c1788c36811704ec04f840f18ee102c1f78b8d01162e2a34cc13b013e103c63b840b07de30fc614808b8492022a194c03106120f04046869b0d321d8c3b987090e3a108209dc13b01ae0ca45ff46d3880e320a194c13b01ae033c06d8b8700fe03645fb855d0576033405280650c32184c1948695205e1a4c5f885771e360ecc61583d70ab60dbc1c88a2c8d2b018c12780ca8653027c20583288d271864309902f0aee30046048bf30b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x100464186d71e892e461f7841307e6022c74b43a98276094405282df05e23c9401883a91722306461580ed0dae40bc0658c291dce020c43885ad1839306609d8251014a0b7c1788c5f17220ea409d8251014a0b7c1788f2500621864309902f1dce15dc2ad8c6310d603b40654b91875204ec12880a50062196c32b8413011614645c88bf3185a142c58b85ed1632176c7734b91972209441678c190bda31da610c6211ce50ea61d4813b04a202948604c199e72104c32d86570a32308460c4f39814a094416f82f117f1308603c8057049200c42858b170bc631821d4c13b014a094416f82f1075205d45fc43a9875204ec7738251014a0b7c1788c2100f2015c12486828753029409d825105be0bc420483a918c531867a880ac875304ec2078b9104a2029416f82f10752317a5c8c1811f910ea609d8251014a0b7c1788c210276103412880a505be0bc403c83a9048213b463083090cf6094405282df05e200c403c87070ee61c441d283c1186e2cac5c843a980ae02b435287630e121b341d48f3f001a07821d4c25109d904ee1d48031027640bc5f88c6c98f3134c7414c4f810641e44384bf198ee308c4e3c6190c262fc209dc13b075231c461180310c32184c2048c6d0aee3a6463b43a982760ea41f789c7205e313c62cc3ef014a13f401881350cb63d14641808507663c6c1d7842d02da31e4841837b11d1313e1f780a509fa00c409a84011e8a325404283b30dae10b4126836f206e28aa4e3c9c7208a32642008c58938f0fbc81743a9875204ec627817f00f2015c817830d015a1a943b187090d3e233c4e3469f814a13fc236805719120dbc34f4c4f806218643098407081e1b8c3698c2b17e315dc74c43a9875240bc627817f00f2015c1d4902f061a02b4186813b00621864309857718b22fc474cc55b163e176c5904bf18d461dcc36a86b502fe00c403c8c9520ca03b415d89d5a0ba05221d4c13b07520c344ea8c58968732443358c9493ab18643098577189e05fc03c8057015a1a943b186cd019202f401889d50ab6291c15d866b204e310a4eac17f00f2015c05686a30ee61c4436a86b5006232645ac8c9520ca101409c82bb035e0e8c5248149029607cc1d285a70b5e19a426980f701ea40d21d4c0c902fe04ec0188079014a015c2068409191632446158c830612091c05686a30d4a1dcc3b186b50e1213b47b6835b179e0d4e23689d482770ea41a98c23027600c40528b4309fe13f4817846d0a0231dc63686190c260dac1d5855b0aee1c1458f87710bb61c6c2114b43806201e4207840b18da31dc637855b061219ec63d87070d8b1dcc388435386a60ea61f783f307ee40bc644435382760ea4817830d06a51aae041824d01950d4e05284ff08da40bc03c817f00ae02b435287630e120eac35187730e221a843b8871b0d2213f42808c89070210741dc83531902108604283b286a700c403c8353078242145ca8b2b18790eae02b836b0d3d0ea60bf813b006201e402b840f08160c3405686a10d461a943b887730ec61c6c38887090752309c6148c3106120eac21043a980f205fc02b80ad0d461dcc38886d50d421dc434b840b019202f40188bf106d61b1464086ab07520e942d6800516852fc603c817f00ae02b435187730e221b5435087710d22184c20786190aee102c061803117e23204355835307492fc603c817f00ae02b435287630e121a8c3b986b5006202945f882bb0296291c077800b01e6156c1aa903f17a52fc603c817f00ae02b47dd9064827704ec5f88c6c9d2f0fd46424bf197e204ec8178c589d2b015c05686a10ee21a44033800316892fc609d8bf118d931ee84283a518720f045958b9297e304ec02b803117e23162627cc2d182b19ac6184bf182fe0fbc06480bd00f210346408c27048e02b435086a30ee21dcc34b86b50daa1c4435583a5000a0e8c5a1cc3d165607fc5ca8205011d1aae12380b7017a01e41dc83bb078231e45ca8b2b009a30f483a809c86a7015c355413b806201e402b86190c260fcc1b5813b205e0c342bb835318e6308c63b81810ab602b458f86a10d4a176c3b887630e361c2421184e90d3d0d4e09d902f061a0fcc03c805702fe0d4c05643aba10a0f0460e8b2b17150d4e02b83f306d640bc35287630e121a7c35187730e221ad435087710e3605fc30986190aee29dc1a9808507660edc1dc8301083e177479f43538826195c32d851906d60fcc018807906a63cfc7d1855b075630b45f985d9209d29de20986570cb614640188c99181241942858a7686a700c403c800b06120d4c0a38c0103362c5234fc35506b20c041848a371f46323a09dc36b07e600c403c80570c32184c09d8c731846060434f8c77061a15dc2ad80ad163e1a8435285db0ee21d8c38d8709084613a41ac469f81920fcc018807900ae103463783090d3e1c3e276867a8d3f1c1c38487730ec61c4435283a5015a0f04120830f97262cac61c413b86d60fcc209807900ae05fc34f830d082202b435187730d6a1c3c236830f018600c4052813a861f01e40bf8057015a1a8c3b986b5019202f40188135202e3ba4187820308f206a45c48bbe8e1f1a943b187090d461dcc35a86a10ee21c6c0bf80bd06d60fcc018807900ae0d541ac830100160ed40a5814707720aec20e90650336156c5f9469f82fe) (ReplayFast.packedGroup 6 0xb842f38ef31885179e06480bd040607fc0d482051d8109b6207813b00f2015c2f3826d185a315c11d80ad1e7a3a1a136c13b04da07ac3878f199e9e090460f470f84da0324206807900ae02b435287630d9a1c1409f8c288e0b01e402b80ad0d4a1d8c384870e84db03242f3840d017a0dac09d807900ae09b41018029036e3a1c78c823b1852302c01980670d221dc4382870e9e330324061813b014a015c6298c0f061200cc03386910ee21c141aa846d08f2047c5e14e87819202f41b580a505be0b8413681ff040a015c05686a50ec61b347828c7f817a3d9c60f426d9866307411d826c97230aec4a645e7881a032405e836b027601e402b8b910bce080c0db8c7918463134608823b1e3131e609d807900ae432c45b4b91881a032409d807900ae2d5682f88b7972202b22f3c0c9027601e46198c39183a08f4136c4ed1d2904ee052813b049e09b41f785e7116e17b48228a7798b2321245bc5e707de093c1fc83ff0dfe1b5c81246ff9922322c7e184fc8bcf0fbc1f983f11d2e13f47e18c8084db04ec45b813b0bce09b414c86fe84db179c136813b049e40ac0318031014a1b4c2f68c791d0e2d5453b4c7998e231dc07686d71eee032a53bc665188d1b4e3698a2b178a31b2515cc8912ab102464145e7827640ac0188079014a28ac167829914ee40bc7738c7f01e6179c7ac84ff12aa11b41228f5294ef28ac09d829904da40ac018807900ae29dc7738c7f0bce3d64203840b1882322c1228c7896b32d6405645e78c26186c27184870bcd31fe515813b014a093c14c826d205600c403c8057179e2f0436b8245179a31e60568fc916b31b1435145e780f203cc23c8af90bce3d4a53bc0790cb6184c32b861b081e10245288519090e31045e78fbb01e611e457c81f11ea528ae136813b049e40ac0188079014a015c51585ed032a02b435187730e2229dc5ac836f1f012d6603c8057027640ac127826d145617b40ca80ad00c600c40528f5116ab0aec405866b019603b464a4a2b84da04ec815807900ae28ac5288195015a2d54638840718e52d5635187730e2209b4528813b205600c403c8f8918fa101c20586e31f92322a528c40f08123242515c26d0276093c815803100f2029402b8a2b032a02b435187730e22294453bcc3918e231dc36b8fc918dd294603c8057015a1a8c3b987110daa1ad405b826d0276093c03180311ea20aec524909302960524335866918fe002c00480f701ea2d6464a83af03e604e416685c30b5e31e41d24a2b80f210342048c8b18e22d54620830904860aec0568a490d46169c2d786690ee61ad436a871102963c940a4426d827609b445bc17f14a109b6136813b053222da136ca2b027609b453b90d11d0e31b27bbcc4f18dd3a1e8158031014a321427e8c891f8630f415d8a49170716b46404a7780f2015c09d826d170602b47bb8a7718d909b6515813b205600c403c80a500ae0dac1368e87032a02b435187730e223e0461c8c7718e63f2427e8fc318dd3e0635287630e121a8c3b987110d6a04ec815803100f2029402b8c7d09fe13f42368fc306aa3e04005908e98fb00c403c8c99188631f47e48c8c84db28ac09d824f2056018c018807900ae3ddc0ca80ad0d461dcc3888a77187231dc7e48c6f010a09b253bc4e30cd629da7bbca2b1d0f3a1c09d4c7b89c60b5483f4a2b827628ac1468c5f145604ec14c82cf14a20a34815803100f2015c7cd8ee718f63d642058f77048a02b435187730e2224a47e4c30921093f1e1aa800b061204645e64f7782760a348394f599f8e310a63dc36b006201e402b86130c36138c63d8487048a02b435287630e123d647bb4f9b945604ec146840f18ca186c515813b0532184c20784870826195c32d8519059e2944815803100f2015c63d8f9b015a3eec0f88b1709d22be27ddca4309d228fa7cdc40d145604ec14c89290d4a1d8c384813b049e1c3a63dc61b0c26121c20986570cb614645fa8bc10a1611e45794c1982fe31b2515ca2b18da04ec8158c19145600c46448c3d057631765d08a48945704ec515817f02fa31745e34a2b827640ac60c8195006201e402b80ad14561a8c3b987111f3631cc63b840b18de0c2463d4f9b827640ac60c819500f2015c05686a70eaa1bc435187730daa1ad451580b7049e00c47c482bb029600248204f89a056310c2058f818d4a1d8c38486a10ee21c6c815906521b630fa515c36b183204ec018807900ae02b435287630e1228ac63b8f8118bb0a4c62e4f8189c6184c30d8487178e11e47bbcaf90bc60d62515c07900ae02b435187730d6a104c271841106d602dc05e813b049e018c0188f510576424c5158149029619ac63f815501de03c41888bb9076a014419b81149ea319ac8324c19827640ac018807900ae103c2068c63183231b45a88c3d190a320415d8243149202b42d385af0cd21a8c3b986b50daa1c440a4814b07463c961d284d3001203dc07a903503e5318e0bf818118e50b56209865b0cae142c28c82d498331034207813b205601e402b8c63183202b45fd824317e9318e209813b205600c403c80570cb6195c28c8c19015a0b542858c730486310a16aca43162e07c416a8c38983304ec1278b9189da0ea635287630e121a8c3b986b50cf63cfc04f8c6e8277029409d83a907de2e4481782511dce)) (q (ReplayFast.packedGroup 6 0x27c135807900ae0c3405686a50ec61b3405281f704da1a0405a86130c3215dc0188e990062000c04f807900ae02b435287630e121a8c3b987110d421dc434881f10d3e426464c83af1f3a323c64d8309070e0ca2136cfbf188d07de018800300ca027c135807900ae0c3405686a30ee61c4405e80c9080e09b40fb820284db311c3328c7c813f184c30c857718563a6464a4065800609ac09d8079013e2554136905f07520c2c0328c22861701e402b80ad0d461dcc36a86b5000625540f880310576202c0a58149001205540f982050416081c85f830a8753000c1358079027609b482f809f12aa0194615426d800609ac04f8955211630f2135c17f02ea2fea04fc09f04d604ec82f81f1006201e402b80ad0d461dcc35a86d504da308c15d880b02960524004815503e60814105820706172e2c7ca8c0a84db1a943b186cd0812015c7fe426b800600c45c88c70813f00c403c80570616102484f90a1187205fc056826d0d460d741b2877318761ad438883af013e17b413580b506530e941dc84388617000c6158c4118e2091c0418259040605fc0fbc1a9075507c609d803103e207dc6288bab183e271c62d41f783e20b3c001813b18aa175c20488aa83e304ec628813b189a05fc03c805703ee316c12580ad0d4a1d8c3848003061640ac0f8430b98b631541d48407119d07de09d8c51027631340bf800318aa427c0f8cc3306de0c2a001c00307de0fcc1fb8c891fba0fdc1f983f119123a5c0188c6d1902429c5c888d28007000c09d81f103ee2eac2ac86b284df0b4413741f783ee000c1948c6d205607c40018031191230f42fc82bb14950ca60fb81f1000600c419444238cd630b21d5c07900ae3c2a194c6190c2632242bb85a483ef04ec0018c5083e3000c0f881f7051a317a0fbc13b18a23f7403c8057081e309c642823b03023f140568f3d187907c6001813b006201e402b81f103ee40ac868900b081e10346318b51190232146368c3d015a0aec3518a490ee6169c2d786690d6a1b5438883a302960e9400480f701ea0ef485181f283ef000c60c800303e207dc03c83291846422c11d806518710ca603c8057000607c411e80ad0d461dcc35a81f7006217a419482bb029600246098c268653000c0fb85e90aa201e402b80ad0d4a1d8c36690b883ef01e402b80c9081e318c6138c6d048e02b435287630d9a13b461380571eea42e20f8c13b18a101960d790be800704ec01886190c2607c40018bab0d6615dc2d28701183e156c2ed8b1e800704ec0f8806506d600c40528057000640ac19483ab02fe318c63b84ff09fa17e42d2846d0a0207da1d5c1f1000640ac0ca803102760ca4032836b00f2015c05686a10d461dc43b9871b0e220eac63b8c390bf23f24439841f175e31ba1d5c1f1000640ac0ca807900ae02b435187730d6a1a843b8871b0d2200c409d832900ca0dac05283ab05761a621d5cc470bf2108c335850109fa310a001c13b03e20194018807900ae1864309830d0aee000c056817f18ee169462640038c2618642bb830d06d6029435086a50ee21d8c34887090d9a0eac23684ff0752000c2d2c5f90e01000e02b8c3100ce000c0ec43a9989a0d6683e8c5a83e301947ee806521a202940f8817f18c613fc2368a2e83e30dac09d807900ae07c482f80ad0d421a8c35287710ee61d8c34886b50d9a1a6415d8f0918450c2e03c80570276417c05686a50ec61c2435187730d6a07ac01880a5205a201c0a580ef001603cc1aa903f178507c609d81f10616432c11d8c22861701941b5807900ae02b413690a704b241a41d4426d80f230747fd8e9483e304ec6268c33214e096463c4065827600c4032902b03e22eac194826d02fe318c63b8c39081617e463785ad164509b6018813b00ca40ac0f88bab065206541b5807900ae02b435086a30d4a1dc43b987630d221c6c35a870904da1a6415d82bd056a31dc5a785f91646108c20f85ab0b4a178c2658f3f06b218bc1858e828d3300c403c8057029600040334329a05a317462d426d987230cc62385f9164619ac2f18c430cf6102c61f41f180ca103c0f88c6305323d1a0f8c40d081e019481580c906d604ec01880570c26186c136828d0532121c19486ad04721a6457c81f1147d1ab61b5807900ae02b435287630e121ab47e38c650e0a423234ccc5708f22f0a194cc43187e2f041848f2f08f21ac4819835484db1034064813b00f2015c5aa840d00ca40ac064813b00f2015c61c8c33047a22da032c36b027600c430c861304da15dc194806502fe31dc38085f90d323132380cb230bc62c8234cc057183e31fc2ad868680cb04ec136832900f2015c05680650d4a1d8c36686990d663f0449f4699827609b4194806503d601e402b80ad0c2618642bb836b0e1e1a646168c231862102c15d870116951c3e0f5813b06521a6460a8c228d3301e402b80ad0d461dcc35a86a10ee21a4401881351d2a019c2ad800118ee40dc0a54329861a0ca435940658cb204ec06480bd026a104c1b5826d00ca07fc10181b7046a0814016807900ae02b435086a50ee21d8c348871b0e121c3c60784110d323dec6474c0f86d60ed41dc83d7083e17e484c40658c2618642bb8065188d1c3e60f8c0f18b606ac5c4426d81920dac09d80a500ae103c13680a90302318c6168c5705be) (ReplayFast.packedGroup 6 0x27c2ad86a997a619f60918bb88017036c1f7800b09df13bc5e644e59e0e184c30c8577019202f405281530052080c82c80fb01de00ac1b580db08260fbc00185f300ae186c0328411090e0ed41dc867d09ca3fdc03d80ad0d421dc438d841f083a142c35485d918111aa62748af68cfb2f440918bb689cb41641b580db000617cc02b867d0d3201ec05686a10d4a1dc43b1871b0e12107485a84e51ea62f4a34ccc470ab6307233ed05901b6015c824807b0d3111de00185f317de19f481586a888eb11dc23a8e828cfb000c5f7824b06d6036c1f785f317b2156c33e86a99e1a102c801467d8006015c595867d17091a7e00190048d3302b435086a50ee21d8c38d87092135179e00180bd0bcd100e2018bc0875b091c60e41f783ee0eb234bc7db17c20204052868182a603ec0918bac8ab302047938153003a03ec2ac80ca83ef094c1d5855d03ee17b22aec0d701b6300a0fbc003081e019420683ef017a07dc12183ab04a60294340855d17d23c1c0a98bcf01f61a260918bb48d03000c2f3c0a50b572f947838153179603ec2d2c1231761157600180a500622f9c7838153179a03ec277c123176507de1d581f7205613ba2acc0e502e113be0018bdb08473c1c5e08081014a054c07d840382462ea21ffc3551e5a1a421d5c409205d04ee040813a83ef40bc2118253000602f4206840f07560ffc0fb8065048e100a211c0cf01b613ba201c07d07de094c0018057015a1a943b1870900622fa452884ed1e0e3db45e743ff800602945f2813b18790eae00180a517b204ec60e41f7800602945f38c3f02773da40a940658306061c5e88f0717d500c6276800b80ae01f4344867a8007000c06b80d917ee002c00180d71e71002e09d80a50062000c06c80cf01b6002c03281f7172631dc78d8f4318dd0c2e6118c770c32184c2bb8c6d0ab62c7a0fbc031172204ee00180d901ae2fdc00180cf01ae1572032c6190c2631546388c9509de0aec3358a49192216b42f18c8b148e102c37f85768017002c204902f00060364052803101b601945c88c4c8017000c06d80cf01b200c462a8c71172213ba001c0310276000c0058ee7175607da005c00300160fbc7ee4003801604ec018865706160eac1948003057629242f282fd18120ea61728a1e8007002c1d59045000631dc1d48c728757002c1d5825d1f990eae1d58c6d06160aec018894c8757100c1d5830b00160fbc0188135014a196c1fc83ff084631cc63784fd17f6021478d83b3085a05b45c9836f02b223a2211c00b07fe0fe4001813b00620aec21188bd1d09108e0f58659191a3c6c1188b9b0416276a201c30b000631c4641800b07de434400183f907fe322c45e8c908757002c1f790d1027631341858c510016000c09d83f907fe314c45e8c568617002c001813b00620c2c82283290756100453b43ab8cae31dc17e8c0905ca25821d4c40118b10ca67b18c5a8617002c1378c39187a0ffc86688d3188509be1f7908a80cb315461982590d01002e09d800b00ca2eac773803103ef186430989af0bc615dc4d641f180ae179a032c00b04be000c0f88065047207dc7f4807918560a648688bcf12aa2944079817d1ead07de0f880650472002c12f800300f2015c78486cf0e6e1aa4056818114a217b2032c1f10006002c12f8feb014a0b7c17080571882020c36d8f0f040630ac10281a904763b02005c1f1000604ec018807900ae09ac032902b201602b435187730d6a1b540fb826f001631b4369900b04d601e415d8a491016052c0a48329001203c40aa81f3040a082c1038fab17060c2a005c26f03ee000c135807900ae07c409d80652056402c05686a30ee61c4435087710d2e00c40058c7118ee3f2463780851e36101485b8b92801709bc0fb800304d601e402b81f102760194815900b015a1a943b187090d461dcc38886d50d6a00c405282bb1492202c0a5814900160024078815503e60814105820706520ea4185866b0bc631f41ad846d09fd0c2e5dc8b9d1836013c18543a980620aec4058079016e101c2028c7d210e19ac04c8bb9009e306a194ca4917423252137c065205630dc61e826f00ca40ac0fb826b03e204ec80580a5205601e41498ff7178213fc07990d284df01948158003188230e40fb8c4704d601e402b81f10276402c05686a30ee61c44203866b18f907de001826b00f2015c0f8813b00ca40ac80580ad0d461dcc36a86b504ba07dc1378c71081217c42a8856718da402463a426f84ba000c01880790576202c0a58149001203c40aa81f3040a082c1038fe9176a2e6460b90d1009e02dc04c41f784ba40ac62084090be215442b38c3d2012311204fcfb91861019604f8c6d013e309c04f826b00f2015c032830d015a1a843b886e103e200c46308c890bc617741378a48813f000c135807900ae019418680ad0d4a1d8c36686a30ee61b5435a86a10ee21a440f88031013e07dc19482bb18463f0463b43298c2618642bb803100f22924405814b0292291c00480f102aa178c0f98bb9213208141058051173a0c2e073809883ef184c03286190aee0c3413581f1006201e402b81f7184630e463b80830ab62c7c5a281a90bb60804136c2051e0507de032826b00f2015c18680ad0d4a1d8c38481f71862307413688cf084509b6064840283ef00c409d800300ca))) (q (q (ReplayFast.packedGroup 6 0x2f4204fc0670062028c05480070006029402b8bd917ba027c0418f0f04ae080c10282df03523b9204fc00317ce00c400385e717b6097c05386cf0bda17ac39b84090aa21c345f4867b17c900c6272809f000e035c06c803081af001c05280d701b604dc211403189ca027c03380070006015c30c861317b22f945ee823b00623b9c2bb84010ab63f4c3eb8fc4813f1394003809f01b30a340018bde813f001c309809f01b23c1c211902305e20a8a06cc0d700062f5204fc007014a184c04f823705be03640408f0702a60a8c01482f104063c645e440d9800e029411b82df00062f6411d900117b9027e2728067000e0b3c0018bdd17ce2f6404f83ef07fa22aa04fc00317ce01f40038057015a3f143528f3b17b5019e0038003014a184c12882df05e21ba415140078006001c34b400b87f231b2003c1f70006002c0038063205611dc01a806702f20194205855d1e0e2f52033c085000602940338c8917ca054c01583b708162f12033c085014a015c033809f02a6108c01580fb076e0ed41f7840508160ee41ac86a901b202b403d8bc120c2310a06cc6a10ee21c6c201836b0bf2107a04fc003014a015c5ee8bbb1e822fbc06c8401015a1a943b18709073a28dc180831117c60d941aa846d08f213fc5f540678006029402b8f0717ba3d045f780d9080202b435287630e120e7451b802b06020c445f18365209500d620690d0800f002c00180a500ae001c05180ab00ca102c27f8a370aba11b418083111e0e2f8c5f2836f006a0ffc03340078016021400180a50b5607dc00590cb00620214052800702a600ac1db809f080a102c5a14007a19600c4001805717de2f745ec8f9f080203641ce8a3706222f8c1b28e950d0e001c0ed439d88161a7a018c003014a015c20690a7146e00ac1888eeb17c62f745f28bd917b600d41b280d900ce1a443b886c91ff9002e0188c8100160ecc81585e7010202940a980fb1e0e00c400185f320560e7433e85ad18790ece2578031801600c481585e7010202940a980fb1e0e1aca1cec6ad17a50b5e6298c330b5a316a018c00b03ee000c18680311e0e0b5c032855d013e1bfa16bc1f700160c340188081014a054c07d80290c263c1c30d82d71f96002c18681f70062020478380a502a603ec1d9800b03ee0c340188f070b4a108c7a2839c8b4b186c30984870c3215dc03e8c8f179a32347d1847910ad0e7602b86830dad0b5e06486da8063184c30c85771e8a000c5f785e717ce2f642ad803105ae293a018c07d00062f7406c839d2005002e00590d1006113be49682d1125500c601884af8d6212a67838613054904fe25784a91d0500c600590d1001600c4783855d03ee108c04080a502a603ec2f68259027e13ba2aec003014a184c30d8fcb00c9108e06b80d917ed04fe1fc807d21960204052815301f63c1c02b80ad0d4a1d8c3668423027e0ece5df8123174d00c6005800317ce434418483f903ee000c5ee823d17b217b412c8bdb035e00c405284ff08da015c1b7869306a900c60018bd90bda09645ed81af07f201f411e80d900ae0194828400b83ee029405e83b31e0e054c07d85a503ee032405e80a50766054c014820308ee03ec7838003081e019420480c3006207a42a88567001511de82f900b1865002e0058c931882322c62a807b216500c605e80a503ee0ecc0a980fb1e0e1024201803109dd100e3448bce80630fbc0fb90cb0006103c03284090aba032401843b38006103c03284090aba0fbc0648bdd17ce2fa45f2823d006107de00180a503ee2f843ed80810d0107de0fb80a50cb6196423b84032056093c2ac870f0bce104c04283b3076e415434a440388ee000c0528705080602141db8be50056054a201c70503ee11dc00185f3014a1ac40408f0702a6156407d824d0d522e0c61f8081014a054c07d8f07000617cc2d684028e0b07dc18684770006029402b870509fe11b44038085076e00b401583011dd62fbc5ec8f9f08020d6c38687370d9e3fb400180571eea2f6a403c477014a1c1427f846d03ee0c34309861b100e3c1c24148079e8a000c02b8bef17b22f9c2f3855b061240a41ad8bd70e1a06ac39b86cf03b51c160fb8477000602943828085076e00ac77590048e0b07dc1868477000617cc0528f450d3e1564126909d00f6416c36bc081014a054c0778f07000601945e98ee91ea6035c60445598cb615622f3c003211111de0fb80030be6029406484770dfe01942f3902b20b21b5c3828a2a8daf03240fb902b0e1e3c1c05e80a502a603bc37f83ef100e1b5c2ae8c91179e310423c807b1ea5201e00185f317923c842d689288e1f000c2f980a517d22fbc36b8f0c8bcf000c23b86ff019202f42f980a50bce28ac5f281530052080c382cc3d0b5a320436b8c828dff032405e80030be6029420386e308162fa464581530b5a00a41018c408bcf07dc23b80c9014a179c36b8b428bcf000c03281f7061a032405e80a50bce3c1c0a9802901f61b6e10186b28bcf0fbc06480bd000617cc5f78bd917ce3c3403e8b2b04062e140d480cf171111de23b85e68b4b16945e546b3800617cc20186a90b5a13ba358c00317c911de0fb847709cb02945cf409f819202f405281530052080c07d8f07000617cc272840b013e060c5e98bcd0d5b16b45e0409fa0b2000c2f9800b0d32) (ReplayFast.packedGroup 6 0x2f6403e805b048e41bc8448bef20522cac0ff820307fa2f5c5c28205002e00e409f80ab01a22f5209fc00316c20f141e08be31d1e2fa206dcc7118de196c32c8b9307d205b41e0815911e903660228ec6806312c4335803081af2e6c6028c9102b20f0445f40658cae196c28c800309f62dec5bc8b630a16290a007c079000205cc0638f79205e3d14186806518de308c63b8c6d200e0c242ad80d7178e03cc06c85ad18720c3c8148c110072003c33f87730d461c1c0568f6d01a2418a06cc6131846031c8178c7718da156c0018b6f0c3215dc32d830b149a04f44938fad02d5035e61180c7205e31dc636855b0c2618642bb865b022e419c5fd84b1061616b461c830f165605640b6891480cb184c00080c7205e0194033cc8f054a06447e740658c260a9400080c7205e031405f80b9032203dc03380d71fed0006032800300022d82032c06500062dbc000c0010106093406bc0db040501960008083049a080c00f9029165607fc102806500f205fc06b80e901b1035e7a28f7900062ddc06b80f7026f03b420380ca81b703a406d40f780062dfc07ac66b16f501960008083049a080c00180f5016e019406d8b6080cb000407a80b701060934101800300ca036c5b740f5849a17b2032c07900ca0eac0008083049a07fc1028b2b205207ac7bc90cf01ea40bc05b8083049a036c10140f58006035c5bb40db803e036600b806881af000c5b38b7916ca2d6c123803907820354055cf8d011d000630c861300020194844817f18de308c61c8c770b5a15dc636830b0ab60504526406581562f840f78064815707bc631409f8c26186c7e5407385720acc25984ad0cce16a42d18e828003184c00082a4800f19a415882b7027d000603980072112000404f40a998e62fec32d86570a3231c42858b168063326432d86570061027e30986190aee027c0748061015231bc6118c6d18ee2fc42ad85ad149a04f44938f8500d102a630986190aee0aec0548c2919021a6c64740a98576184c30c857701d2018432d865700ce13f428e80ab015216b45268faf184e154c61740a98c2618642bb8c311912326c1b68557148e2934516839f085a28d2033c2bb00ce16b433590bc80cf184c30c857701d2196c32b8c89193212c406b80ab0063146406d8c94800301cc003809f07de02dc03080671e82186430980d909c6101c7bc8577000231bc5a98c29190202a464782bb0ab602b452386a30d4a1dcc3b18b490e1200c41ab40018c26001c30c8f4100c201cc04f80d90aee3de420383ef016e019c0008c2318da029c63b83090ab602b42d686a5061629343b1813d0e12249c1ab835d1f0d00067bc83ef016e0aec0788001149216b460480df015a1a8c3b986b50daa2752078c1df1905000615d86130c3215dc7bc83ef000216b40d98a4d0ee61a8c05680df17e6156c5ff400187de02dc0308c31181206bc06f80ad0d461dcc35a86d503e607e4102839f1dfa051400080f11f1e2ee45ce80491f69036e15d866b1486142c60440d9816e186430985770822104c05580d90d0a31ba06cc0d918e6326415d85ad2179036630986190aee12c436980d7061616b463b40d7857619ac5238c310aae326a055c38d0b363bc4036409f800618643098b6716de2ddc5bf82bb0b5a15dc8188b74800f0eac033809f17d22f5406f8007205d027e81783ab00e6019c7a083ef081e001c05380a9013e301406f8a508153322c06f8c00813f0aec7bc86570cb61464258809f14861dcc274870703462ffc601830908360d52053cc7101be2fea04fc7110daa1ad425882bb0746027c0f98a4303f2052c0a483a50cd2170c2d780f701ea134c166819d168e3a0a051c00316c6037c5bc4073987e028c62383fd183a016c0018b6901d201840338f4117ea01cc05380ad01a23c5c5c640a7988e0ff460e805b0d4a1d8c3848ff709fe30f423683090d320d6a039cbf5187e311c1fe8c1d00b6019c03980ad01be31042038665188501ce62383fd183a016c0018b6901d21a943b187090cca310c61e840706121a64620835706ba0d7c61d804700e5028e030902f187e0eac62083f1183a016c0018b6900ce3d0420780a3015a03545c680a580823ed2051cc3f187a0c245ed8c4309620fc40018b691e821a8c3b98711074a0eec1e08c3b171a011c7da406780ce090c1208c2280cf0eb461c40079ef2103c1f783ab1e8202b435286a70ec61d5436686f1000e019c05b825304f9027e00481af029630a42588c2c80cf0b847bc809f20e2019c5ec409f9ef2308c033c253035e13b40f0403186ba01c2003c6a70eaa1cd435187730d6a0fbc61c8c3f17b631046218bf50962142c1a984f08007029400380310006096c14c8067013e3e9c053840b0ab1027e0018bab000d019e0038003051a3f9c0038003053240ac0188f4917fa179a001c0a5013e0214001815300560edc20580a68007027c04280670062028c0548007000602945ec8bdd01562f6c12b82df04060b8401681f1076d02ae033800317b2027c5f280310156028c05480070be6015c30c861301ae3b9c2bb8f9f1e4624f47ba8f350d0e3c6c1b58be881af001c12f90ac813f001c052809f0102054c0148f65013e3c1c00380d71dce00c400185f31faa16b47eb40d7800e097c7f280a79e0e00c40538127030a3012053cbbd02f6)) (q (ReplayFast.packedGroup 6 0x19bc3c187870f0a1de43ba876100ce30e412c820301ae005c7da40678b4e16bc15e86550c22056c1de844309a9002603586130012019c004861302960644152414b800201ac0a583588273287c51284b10b5a3262004c65700020bf403590cb02fe01e4001865b00122ddc6148c53191e300402d82e501ba06740418139191a068c04381b309fa14740f786c30eaa1a9c78e80ac83670fbc0f941a398a6300406e80790cb62e5c0b680d702b2032447084fd0bca1404780419d98a630041728c8f0cae0bf461f82bb144a03c62ed8a268013195c00082fd00d60024078814b033a068c001814516c5068e04190cb02fe01e4001865b0cae0b9406e81b318622d9c7db81a309fa14740f786c30eaa1a9c7bc80ac834730c430c8613080e30ac2bb81a283670374172808302fe01e432d865700b606cc1fe80ad0d421dc436081f103e613f40f7851c83e7016c04180c903fe081478241f182fe01e406e805b07fa02b435287630e120b9400181f109fe11b47b88b7483e3020c00180c9080e07fc1028f4c8367016c06e82e5010605fc03c80030cb6195c5bf81b309fa14740f786c30eaa1a9c05683f9191107be28080e30082017c0d381550752026a0d9c05b0106032437181ff040a3bfa0ced0cb02fe01e432d816d01ae032427e84ff0a0211b40ce8bf3181241ec5c3805b01a602b435287630e123dc45ff419d82fe01e417280dd033a2e2c0ac8799046d06760bf807900b608dc0ac8b9d07fa02b43528b950ec60c242ad870906b5052e000806b0296051407b414b8cae0bf432d816d029630243358c0482970b940a5866b16ae2e6c0ac88db117601cc470414b99322e74258815911b503c68658c1f17ee0ca462d866b18ae0c3c02d817f00f22e3c06880ad0d4a1d8c38480d7019213fc2368f7281af020c32c8f3303fd002632b800105fa01ac865817f00f21864309826105ae07bc1ce805f01ae01fc07180cb07de101c7bc857703e20aec078819d0d461dcc35a86d503e600240d7814b036630c20f9c0e3008201fc32d865903e607e410285ad013a30241f182e51d36289c2fd8c9a83e3311c5fa8c4105ca068e2fc8a7881af0004035865705fa0b5c32d8659046205b415c80d703de195c00082fd2196068c20384fd0a020aca0d1c00100d6195c17e82d70cb605b415c82bb0cb208c40f881ef001e06bc02d82bb219605fc03c83ef07421dcc35181a301e10e8615d80790daa06cc0f9820b17390ae632c82312196311c5a68c1d17ea2e3402d82e502b20ac446d88a91176238426084b30b860b1415c866721550e760018b7f16d22d8c2d682bb1e550b5e86582d7183e30cc816832918b6203c52481b30ee61b2c7e08c5080d701ac12c808303fe081400090cb02fe01e41ce8c2918a6300402d82e501ba09bc782439d800201ac12c8fd90cb2020c12c81ff040606dc11a801f002e0814865817f00f2000c13783a1081e032c071839d16d50e8632b82fd219605fc03c83531f6a0e760018b6716c63ea402d82e51e090d4e001865b0cae2dac5fb8c5701c612c406584090a3231542858a6705a2290a035d06f00d5035e5f990a9171501ae000806b187e0aec0018b7700be314c32d865705fa300417280d701c60104185840f09fa147403681738c32184c1c681728617287c32d8657191a139c28b8a2081af30fc6298659215d01ae06b84090002432c0bf80790006195c17e830b16ce307460f8bf300be03ac15d82e501ba1ffc5128a1f073e0e842588a19015a30b435084fd0ee2140421686c1034e055c0ac8ba717160124035430b8cae000417e80d70812432c0f784fd0a020acc18582bb06a605141ce43a9885a01b21cec00316c60b945128a1f073e28641ee842d16e2285c1b08b7486a7000406b81ef2196195c17e840909fa1404159830f800605145b5430b800605145b442b380b605fc03c865b0cb208c40b682b1057606bc15981f106162e1c10580d313be07cc1d08fa486170c2c15d81f10cb61964172903d144a30341cf804514323a3c1f5430b80062d8c8548b5a85670aec02d807900062dac5fb8b8f00be03ac0688159114e2334462820f073e0e847c7803717490ac60bf807918662e345fa815901a60b9411bc1a711c2236c36183a1201d07de35380ac83df195c00082fd027e05140efc65b0cb208c40b681df057607bc0f884b1180a42a45cd41f1943e276c172820b170d07be5fb8b8f18ae056425888c483bf30cc5c68bf51886056417284b111b504fe0018b6916d62d8c27d82bb0751035e06b8c1d0576000460f865b0cae0bf45f982e5143e12c409f8c2c833b0fc47d941738ae617a20a4c35d00d50516020805f1f69035e00081732196196c32b82fd01ae04fc071805b02fe01e40c282bb035e076c35187730d6a1b540f982051f1606740aa8149028a03cc7b041db834631546018c9101ba40e20d1c3f1015a038406f8bf6833b038c02f865b0c26186c7c5816b01f23cda0c2c6570cb614646198bf51886310417284b10a16299a06bc65700020bf432d865907d205b409f86590462196c32b8519030a0aec06b84b1118a28cc5218a1f13b602240cf8b86830b195c32d851918662e345fa8c4318820f04172850b14ad05ce0018b690576196c32b8065027f103c007c51d09f9000600080b9018a05cc0078be117ce) (q (ReplayFast.packedGroup 6 0x3a4000806b1ea9003e015834e801b002c12780630002000c5bb800f16fe003407a8081031a04da006c00320562da42d683fd04863c1c5af805916c605e403e824f16f2028c05686a30ee61b5438882a7029e08140fa800d035a0e9c5b283c1044e2d6a007c00316c605e403e824f2056018c04083ab001e035c2a885f103d2031c014815280cb000c5b6400b8002002c001806516dd01ae02180810cb6404a033c1711e4d002e000800b00cb03a402f80810cb601a478b801500864042005c1350be602040018b6716ee2d8c123817900162dfc2d68b69049a080c0148eeb031a03d2005c07d00b6000c12983ab16f2028c1f880ad0d4a1d8c366800b03c206a40d7820316d1002e12984ec80030004815800b211201945f08bd517ba0b9432b82fd04ba000c5b0893517ba40ac5ed865917ae08bc103892c80cb002c5f38001205642245f2830907f209745f08bdb04863d041d5800f17d22fb41b48bd500ba05e406f90ba806311941a7400f849e159c2f5400b800240ac7a0806300061964032800f16de31bc6268c39001631dc2d6803101d6019c0368043008a01047c2822f181a2e0445a406798ee31340018b6f0c32184c1c68c750ada31b42fb8b388063003c6378001205630e47a08065001631dc2d68bfb00062dbc03180a501b5002e12e8fe900162fec0ba8c4d01ba40ac23b8c6d00ba02b435387550e6a1a8c3b98711061230e45a786570cb631c4868840f0a3231cc258850b01520e9452184f10b4e16bc1de82b5057a11d2007c65700ca0bf4000902b001e314c6008c3f05ca0aec512830b17fa03c4647400f8002019432b82fd00ce01ac0078031057604fc03180f680e706d40ea40318cae0bf48158477188e40ac6198bf505ca19ac621840701ba0ff40bf8f410c26186c61e805d015a1a843b886c1006201fc0f784f709fa0644241403187fa3d040bf8c3317ea037402e80ad0d4a1d8c384830905ca19ac621865b02da2e3415881590a02238427b85e308da0d6a007c00100ca195c17e8067205601ac03982bb027e00c403180690cb6195c05980b7001d01ce6198c47169a2fd462082e50bf229ec5358073144d00c60c280310576315c60282e5027101ae000825d1fd201aa09fc65b0cb2010c0208f85008e2e041f588c5119a0e7c45f40f781d601a2035c00104ba019432b82fd00ce05fc81584771e82018c86880bd016e031c20781df030a01ac1a9804103b61a8c35287730ec61ad436a8709074617ac815806b02fe018c2a88567029203dc1ab8c8519062ffc64384b101c217ec63d4067a056000c5b5813f17fa0e72032c0650002000c0338b6e80cb01940018b7700ce0002032c00100ca019c0018b7f000640ac1338b6880cb0194000824f1fc903de1fc83f11905035e0018b6901462de45ba8b7d04860fc402e8309014f0da47bf4065800240ac7a080630006318c0328b6f18de30e45fd8c7301d20fec25880a718ee06542d6886d18da3f2438887730d4602b40688f171725029e63983fb00062dbc0748bfb2056018c1d58c71014e31b416a805d061202b435187730e220e941dd8c6b008e01a2032c00100ca019c07b4065800240ac1d5806700c901ae32b865b0a32017461e8c8519062ffc15d850b1019019e06c80e9049e40ac031865904f23c5c119406580062da415d80648013081c277400180122f6402d8be700fa00045f090cb17ba17cc5ea817905ca0374033806b21122fbc04183fd015a1a843b886e11e0a415c10285d9060a0802035cbe117b201ac1fc8be480d703740bc805b00fa02b435287630e1201aa045c0831d0101ae20785ed0bd203142a884ff01ae2f92033c00100122f8432b82fd17b2432c5ee8bd501ba2f9c03e817900b62fac77c80ad0d421dc437082e500062d84033905700d642245f7808302e617dc5f6406b80b610242f685e904b215447e9406797d62f540018b6100be2f9c2f9865b0cae19645f485190a16299c1cf8a57014a0fa2004c009000231bc03c8bfb02ea019c7fa806b033a31345fd80dd1846016c11d80ad0d461dcc36a8c7700062dbc02f808b01d60e340a5806d1872004c0b9419d98ee313406e8175184608ec02d807918ea1554630414b8476000c5b7805f035e16b40fa8207041630445c980451f69022e6268bfb01ba308c02d823b18ee31c42fc814b0106022c13681fe81170314064808a82973d2c61c406b98ee31bc0018b6f18e612c4627806b029605cc63b8c4d0c32184c2b78c750bee1c020b9c0eb00be19641c68ea100da005c02082350401052e6378c73096231dc5fd817500f2313406e8c2300b608ec7fa80ad0d461dcc3888c391f9231b2035cc7318ee2fec626865b0cae31c428c850b0bf22c62033cc4d17f6308c0018b6f00ce052c0b9800b00062dbc075815b182206ac20780dd02ea08ec02d8079168a4324035415b80be056a035cc3901ba05d411d805b00f201ac0564173881e05ca0adc04500d901ae35287630d9a103c035414b881e41b404540d788da3dba033cbfb02ea01e463983fb00ce427c62680dd00b608ec05686a50ec61b3461c8409189a01ae11d805b1ff9019e5fd817500f2313406e805b047631cc1fd80ad0d4e1d5439a86a10ee21ccc25885d70cae0bf40018b6f00be2d3c32d8c710a3202a4285886514ce290c27882e70c5e) (ReplayFast.packedGroup 6 0x3a3fbc5810fb11f6e31987998cea191a3b8ce211aaa082c7144107820e1dc23c6c5910a8d1e1643c84e710e1105e20b85fc8f0702f4057843c8f0310b428e477f95ca19ba3bec4e107d11d1e03f80830ba61d1a3bdc661046105be03f808109be04440b7477380fe02043b947798c72120a3bbc4d70d351dd625288788ebb148c1d5415d83da020c3ae877502b205746b947758eba01fc0418d0d02ae349a3b9c4db02d91dc66af8d0b02b235823b5c66102d91d8e130868d0bf91d8618586ec8eb71d6c130475f84c20b5c1d6475d80fe020c0408d1b1b82057c6b74755861616ca3a7c2310e9302ec057827c8e8f073c119467f8cfe16ca3a2cf990cdd1c6616287188e831d0444485c90fed1d062de85c30ff51cfe2c387e48e671ccc2e285bf11111cce44085bd11091cbe399872f1aea057469447338e66370a39cc22904f11cde21e83e88e6b02ec05782788e6735c40af8d1e8e5f055c0ac8d0e84ab09540dd81e88e53093c38b4321932a260c19089708e33170c0f682671f620afa0dfc1bf0c3d1c5e0da81e8848f091c0c38f828e27034c06e8c9e838b06ac0e247118c5a19ba387c02b0dc639c408a470d8b16161c54c46d78b8a1b5a384c5810b0a15f454a47079cfa0eca382c06108fd1c0626d8ecc86af148c1ab46ff80a613ea37ec2c904ca3a3237dc5ff0d1a1db2379c4b107491bc611c823b1a611bbe041825701951ba6029802e8dc714b4370c63b0c3d1b7e2a685d10ba6028213fc3590f1a1cb418585db0b621824336427784fe02d413b46dd83da176c71246db89c2025c0b8413785fe04dc28e46d991820b2c50d46d78a420eaa36ac561057a1cea369c4d70c811b3e26b8462829b03ec0a646cd8bb619ba364c33708d51b1e23186c38c3a151a358c2c30d611b06073843a8d7f0eb41d3c3a70e990d4634883cc868f0d1c00c83508d7b039c04e46b5809a0f5c18883488d6719cc33146558b7e195225ec4eb09791a562de86948d630b4416046ad839e0a222dac5c304ce0b542da46a98c7a121a353c63d05411a9619d86a38896119a350c33b08d51a7e130830b0b6d1a6e22584648d33138c76c46978682153234ac5db0b691a4e33b82fa8d230b5438a468986763b2a343c52b005d1a1627384b88d07095c16f43cb8832171c1e546818a5614a40174665899a199233fc2d504cd184626186108cfb070c33dc1110511085e13282168ccf01f403b86668cab01f403d86548cd31da43a6466788320f2a332c07900ee0b2c0cf81628cab148c2db46418cee198a308c445097517ce026809a8bcf108451b83111d4517967d087068b5f136c0b845ad86de0dec71741899aba156c6ac40ff831203fc0a645ab8baa0faa28dc0b7016a17b228ac51b0cbe14522d4c0e9008e3a6a13dc5310c3d0946128827a8b4f108c1a445a58896118a2d1c0ed04f915761fa83a08ab3039413e453b89ba198a29cc25104f904de1288193026d097e0c9825e8a6f112c77045358a1a107227dc423069913be26782b084bf097c75844ed832613fa272c4dd08c9135605a80b305bd12ce016834a895f3ae40ea44ad808a3a9a254c30306a911de12f82de88eb1c6c20e445d9d760d5a224c0e707ba0272211c3150626187a20fc0431d4d106e08f863d053d0b6636c904705b102ae03b80aa8823016c5a2440387ea413a1ffc4e320c10ff62bc8ec2876f000c27d437f87020dfa1abc6230a71076602d81d8811f01dc04741f580f607d20a3c079028d0d5602e835683c301741aa41dd80b6077208cc05b03c1016602c8118874b01f41d2408d80ee0232048c07701210ed6312845c8767188432043b18c4614ea1d6c6230a690eae3118536875301847ad43a78ed61cfa134c77904d10e8e3bc86dc87431dc4829439d8dfa1bea1c6c6fd0ddd0d6e37e86be86b31ce439743538e721ca2194c7390e310c3e39c86bc86171d743a743058eba1d1a173c75d0e2d0b5e3ae8740844f1e1411342d58f0a1d2215ec7850e890ae63aa8734856b1d5436142b38ee61b1a158c7810ca909b63bf865484d31ddc32a42678eea1952130c77d0ca908de3bd8654844f1d7c30842038c6a1922100c0830891028603f80a0813b01fc04e41ff810a0ec20fec085076907a603181e883f3020c10141f3810607f20f8c08303fd07be041820080e3017c038409b80fe026a04cc07f0131047e030811e80db017c036414d810205320a8c08102a1077e0418fec83b703ac75041b380062dfa0d1c00316f506760018b78832b000c5bb418580062dd20b9c00316e1054e0018b6a829f000c5b4414b80062d9a0a4c00316c904fe0018b628273000c5ae40f780062d6a07ac00316c103c60018b7c81b71d7436f40d78cee39e2056c5d5045d02a631a8644814b08f406e82e504d101ae33b8e7a80d302d42f740678baa0f8a006c65f05f1002e3798712800f0194000825105e20b7c059827c80030004001806b0002000c034800b00ce40ac32b82fd00020034783800316d62d7c5b182e5000e04845ae400780062da45b58b410cb23fbc07d8b5b04623bac10589e713ca06344e985a70b5e001c5bd406b801a2dba034c00d16ed019e2548000801b0034035805f0cb601a47da80b300cd003607d8fad1dd5002e0058001001a000c5b7806b00c63b12006c0011e0e184c150800b001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e1b7809e838b176c13f403380660712386c57d0e1912f622384bc8d0b130434246678b8e199a201c0df08050ffe08b83fe8daf06342f540d1806e03420ecc4e113bd05462de880681e715ec36b400380063ada05fc07900fa2f9c5f2807b17b640ac5ec90a717de18643098a4e804305440158f27018e28dc0c58000803f007c06081f9003a02fc7758f4100c2017c80680f501e6061401080c3146e06541fc871300c6052c11d81d9034613fc236817d1f523d4a53bc18d0d95295e339820294a3183c25d4a4f8ab615dc3eb4a4d8b8a0eb2524c40f11af064c27e4119835e046236cc6d905860b1c46b48d985860b1c46c4a3f898628fa1abc32506ad291e5238a490b8e171455f4a49948e2ccc2e58ac4948f16f42e085bf158127de4fb85c915d928fe26884cf11dd28d626b846491a716244694a2f8b12160c2c68b30945b0dac2af49e78c76149c2b6493f930216044bd43fd927e0ff21bfc93f06fe341a49fc36f146924a64bc88d38b1a2712191c325064625ba42fc57b0b12161c54d4709952e1c24549485b80863a92428c1b703a920a606a83f7015520762638eda8dab14bc017420183760802365c1031dd517ae20584fc8bd317a406485ea8a1f148436b85dd0da9121612781e887a303842fd848485670acc3654279891a124424b8ae680ab143c02a836f00c2017c806835d06ce0d846618cbf04f228bc1e8881d0e0a331423784a70d66217a40ec06100be403474947f18a860a223c9c4dd08d11e462e285fc88ab115430f46f189fa11fa02ac12500a91a3e13282c905dd157e2af837706fa399a2afce5b0706397a287c0550a1e157c08289e68abf143c096805481a3057c068808c8a2318f415243d18042004426b83d08a1f015402f80611982048466744158c3a11a21efc0630c7215ca1b1c36906c5076627180c3017e018402f8021003a186c309900d146e3bac2438479076e2142047c213011d06ae0d581d8870b17742af437986f233ac1bd8e3886f30dbc1b08ce880ab0de41b7837900c201540998d9280ab0154271870507bd0de61c2805486db0db41bc8cf4870b138c382806100be0e1466083df88e21f2a1c2c4e30e0a11bc3e5409f86f60e1472f405580aa0dbc02a8061013e0e040958dbc84f3030c0588a46813f01541bd809f1be601840938dba813f02c41ae80c3087228bc516805504f2143c04f83db0006198a13cc09f00060d7406180b106f60e0472e8e65149e292204fc36f025601846df83810a2236f202aca2f145a0d74030805f013e0ff413c868f125233fc660837319ea0a0466c81ab07be19dc33988bd199e339406f86f105ca015420a88288de3017c45e8ce516e61f8c3f385f91ce5015611d817700aa0b940ec87931e211a3e02f806106ce330c0948cd088231a3c5d143df8a3a0084008846107a313641a4427980be33ac1b38cec813f234c1ae80c30162027c21c41f39a060d8467e409f945e28b43f886f105021444287809f07a23a4c02f80c10162007c2ea83df04f207cc6538ce510b61eb21e8c35d018202c4031806100be0d841b68cdf197e333466b8cfd035605dc33183d10ba217541ef8cf70b3609e4652807d07f2154467180d10821027e06180bf00c2027a378c3db07ba0f3c1dc8a2f145a1fc4140881d0de23a4c389c05f147e054a378c2e104c608d449f805f0e260304030801f03e61e443788a4d14a232e40948cc894a300e47ae808e949b018c02f823b0472336a378c05f0e26018c0308055194e327c6548c9d0de205dc1fc8f04927f030402f801f040a07cc42d8ca1040e328a40eca2d07b60f3c51787f1103a3a4a42dc20b0426335240ec0c1017e0b7c00047f186ba030c06080b100be33bc6808705127e0d9c1b08d0519f60a045278a4d0cba19dc2d1881d0872216c67383dd04ca08d43f84a4f804200441ec84610691293602f8d0106c233ec1b38d0503460d7406180b11493198c523c3db0871290e840814e947f030c02f8021146e001a1e8c0c301620f4421c492980c624a470b4a3587020e147334a2f89461f3a516c05f145a32c4030812b1acd28b61b7805f00c228ae655812919590d8e1b18cf8944f148c2df83aa943f149c2a44a198c3a185424149c78b42167c293854c8aeb18e44e345718aea18542b84a1786de39124f3c0611b26048c6bb49e58c4e19b24efc5d5012e0fb24edc2d11db117962f2808c8f3318dc155879893ab174c331492980c6017c1b3838119c1249e4938928938f01844aac44b090524a649484910f9d24fe030805f198a11cc680492980c211fc3e54927818602fc27e48d391a6018402f88e9825232f2469c05f1995233e0938de891830ba41ce878e917b0304058827c916f174c2a748b58a4e15ca208c23b08212226181836103c10106020888880d302dc03448ab862207fa02cc17d01e6016218cc3190c3d046612081189113038c036488584c20c2c2d8488186161cb243cc061023e008c06548718e56058a436c44b101b18f430f474b808601ba305c5230759146626d851884ff16f4273827f0c1e182c3a585b084ff139c2de827f10191e36293878c90af18f423e46bf8b8a176c29186bf0b61203e0868288901b130427384b48e77176c1ab85230e760b542d848078bb214942d847ff8baa025c11847fb865e0cfc017400f802a) (ReplayFast.packedGroup 6 0x30f60f686b098770a5c30f4a01940228223d5c1530f5603da61cc335089a11a261bc081005d309e0428c269867054c0008a43029109d605780bb04e930c680e816c985f011c0374c2d859e3082128c4d504a11eae78787ab0416053a615c1b703dd30a600f816d02e2020460f80fb1df601440008c27862200ba612c1fd0a520c442a64c2384ae07e2521cf0f1485307e01680291dd63c7c0638c1d946e000260dc31703fd2f16151829f031e047a5b2c5c116c9203640683fd17893066140806497c302cc5f04c1789aa027260ac25b03d1106e16182d105d50a7620d829c98273a2c0848284972b12945ca4c118546040430f4c0f86d20e0c6754c0d8a9214a42958289179304240174449809a11225cec0550f792ce612e81e895cf13a457e4ad996722b6252ecb9d17922b9a52cca5914b90ff631e83fc8217137c738802f02161192524ca4909fa13dc0c885109817073c11a477d812e1df256ccacd09d62b625e5c49b17951ace26d86b2981303f430f4bff89c216aa49fc93f12fd27961688a988f131e244f24a5d97fe297252cc49f14b1300e24f8c02980b189c3834bf7893e2fda52cc49714b1300e24b8aca95072a0c24e848d15153006578848d16212ffe2468a6497f719cc76b4bf7892e2b4a5d8c44509862ec2541cad7092a2a0a5aec39716ba3a9a5fac4db066e10b4770844d17ce19741f18eb50a2916de0f585b697e70f6c28e45b7873616da5f8c5230b612fbe2bf8b3c97db162c2c3897e8887110c4cf4beb8c7615ba5a2c73d16892fa633b8be789b614725d8cbb104cd2f96271851681233e840484be38ce61e025f0c0b709fd2bfe35e85ae951f125c57f8537151d2f7e26f84649103220473b4bdd8a4a16ca55ec4c515792f6e31c861f0dab14b436a4bd996fe00ba5c8c4eb13f92d6e18e8b908eff014c1a5802d03a91d762c38789172508262ed8208899313244c8475780a612ba106c4510dc508262c385cd0c460824134826716b61d6416a85ff040e2f4a104c2090eb21cf4789875d041a2f4a1abc0e10bf208fc781435386a60d5a278c77f0ead0ae6154821083ef07dc15c84f097af0aa42c98ea8950b2a144c94a798b2602a2506c675055a080a108c1110509082629185ff0412084453c8bd29417282c2de85c30b7e28325eac4e709d22bea5e9c5230b652f1e5e382e88eab098429187548d93138408886c897a3103418c8a36979f22042d84bcd88460d2a5e5c4a309222a02542c49d091a2a125e4c4a315052f1e34686f8978b11447454bc3818e10ea5dfc26512c12ef620584209777114430f4bb7880a1082250c4a1176d2ee62ed8b8e894312642508970976f127c4c94bb587360c741f1475b84ca1d6a5d9c2a905092ec621f84b6975f043c0e98288975b09942ff4bab927209944b14ba98cba0bfa5d3c26918492e9620581fe9743176c1328b8e96bf149c5af4ab38a4e152a552cab315492e7e00b802d06912a9655284cb09822a8a552caa5098a2b624fcc5270dc127de4fb85bd0b8627e25cec49b093a2a4239bc07f010a02bc05e8736973714942ec85b29733044426f846a940312445004b95892e129c54245098a12395c2868df08a1314242838dee96a32d441f54b938bb627924f8c39f038927be4f785c10b8616f44f84a05940a2c8c2e18a06940b16f42e48a04958b2b142e185bd1429284e50985c10b8627ca509ca130b9e2b1a460c8c10cdd2e462208462971f1bec5d14b8b8bba16042fe4b8983ca15ca5a4c5d116912e1e2ed85b10c1219ba5c2cfdf07252b1659f85c9142527be4f78ac50b9e28425c1c31103f927be2e385c913dd2d062258b4094172e0c2e485c514152e0e59985cd1421026602480989703132c2608ab6922f13342608916969b139c5a64b7f8c7614bc30f4b7d89d6139c5834b7b96f62c6c263892496f71304266891a96ef187430b8b7696f3130444c4b7783ca15da5bac4eb15fd2dce028834a96e318e430f4b6f89a6226a5b6c053009e11a25b2c5e316ca3c5438847078b7e1c1c3054b6b8b9a09a2559c4c3099e1324559466d89d219b25b4c4cf04c10af615e87648d0f14843148ff08687153c2a483430d0d2d9e31d82a296c318a45b040a18096028218cc31706312d9629285e30b612d8e206857696c315f41d94b5f8c7215b25aec38f008e0e5a5adc5230b7e2d5e75d83aa910b148c2df888496ab02dc51b4b538c7215da5a8ca37080a0fb25a7c19b11bd2a3e2538a8e969b13a457a4b4b805200ac0fc80c9146d294606280c716951d0e20985fc86a70d4c3a1469f8d3e181430385b7110212ea34fc2670d3e10fc5284b4b83f22d0e0168a36953716045a1878995361e225a4c3390f192d1e7898b458eb217f25a1c62d0bba19b2574cae915d92d0631a847c95d317745744b298bb6178c5944aeb8bb6178c5754b3989ce13a456543fd88a6187a1bfc3fd06fd2c062758b008d53114c08d86a8966316fc53745b98a4a178c2dc4b2b86721532560c343157f07442a64a9b8ed22e8a54cc5dd0e212a561348a938ece2e8a53dc5c5056129e61d383aa949f16f459b4a2d8c4e39fa4efc6690d29207631185bf0a461a7a403cb3f0b8a2cd2287c57b0a1d0e1631683848e7716fc39d424780b6091a1abc5bf06ad1c4e2098a2c86c70b1c40e408f8072023a13fc37106c5)) (q (ReplayFast.packedGroup 6 0xada629c1cd021e0a22353c2830d4e073408d802e978f07941468cad07fa1ba215dce371c420aec6ec4bb1978e17fa566c311146d28561328cbe94132854504841913e509e613c8bb1093e1294566445b893e116a105c20b1a9234bc1038d409877197417c4bb184f22ec45834bcf885a3a8a5d8c27909362b5a57bcaf709d22c525cdcbd516312dde0c68eea96e3185c1504b6b818a07a254fc5d5087123a66528ee68e7f23a439f4a5d82121ab243ec5bd173521ce19b8ca090d7174c2a646898c2a185c3444865863a0e6c5ff485f85120c74629477d85922daa35cc1cd02260a2235bc62517611a762ea877c874b185414f421387ea061c1d0414787ae2e0a06acd8902b23452005c3f501aa0f0425881470d721adc005869d074a0014046420b841638741078e028417084c1058dfe8e1b197c0b8455d81be1572384c7090e1a217c54f484d836a1ba2422c439107a10f42ea864089533b740f44047808e3a9a1afc3f306be12a241ec43909b210f23f0c0ed0fc115ae2b4856a8f8b05ec3e2483b96ee2dfa080c10118751f861298fe280e303ac03847c587ea41fa3dac07b04863e0a374c4230dd11b960c8811e814b029417281790dc912862508a5c8f5f0a0c14287a7809e04523cbc2d112951dae6cb85071b311cfe665812b1b1d04c609581310266358236ec053069d0c3e18781a503362242187c9630332226a136d01b128d08561b5835f19f905962258b708037006c39f86dd00fe008c00980810af2059410a88730b1a1604418886b143e2acc3b5833b0229059639f874702bb05743da401b8f6a006c39f874702bb01fc04081690f2e1ebc0ae87e080371b7400d807f004e004c012816504da1e9c61b811109b6213424c887c84db059439f86dd00fe008c00980810af2160413681150ed6085450f849f1089085639f874703860852136c1110f2d0596082873f0dba1884011801302aa131c163813d022a1d1c3a0826d061e0594401883b01121f1241dc7470f5d200e2e88802902709b418781609017021403f80830102022469e8d1b073e04f440946c386761b0c367480389ba0d0462647f7867616923e9c4d70d411f364058803073e204a2dac5b5107a130441d45b5898a132c43242158dba18843e687e10fca1ed43d781ed0fee163416287bf16921f141cf8215098a17dc2da473f8fa61cfc36e44b5873e17045e784b499a30aa475448858c4622125c0c5d51d111bf62e486fc8abf15e41b8855e8dbb1b743f546478c6e02ec057807f01060aa413e8b810c8d1b76668878519a218dc2bc82a90c8e02f405d80b9015e01fc041865d0ce617b427e827d046202bc05d827d0f761ed43d786dd0fc933462bc87988f0b02ec05c82de896f111c25b46dd85a2020c13286dd0f0a38b2053c05d01aa029a5c0c65d04610d0e2e88342962f17442a3441589ba0d0420a86968d7f0fb41f4831d07361afa55ecb81157a2c5a55fc5d3068a2afa667c23301ca026a48bc9171242131c58b4cc987ba17ca2f2c0d518da0f042f24ae38b8a14843af445b894a2b8a01ec03d08b5331631d82a499871b347cb8a2685af098c16b4cc1981200ba0c7c29f0546063c608886d023d12ce00b84b2997f0b241744cbd8ba6073c50f4cbb8ba6152265cc4dd0682118a65ac3fd005d32c632c822f186531ee26f8c7a995b3074188800099571ddc26b8ca980a2118a653c5db0b6532962078fdc994717442a74b8789be11a23c5c617053d096612c81f88c0b16f43c5830b0b622e1c3028f988f171e2c13086030cdd328626e846a993f18942688268993b32744e289d10af6272a64ecc9d138616044df4c9d8afa161c4e446e5834e0ad437248e9826623a264dc133025232ea64cc1e9052a3b7264ac0270695324e33b84d70a2d32460bc8d8a991f008407a4c8d81da10e21aac30907f20d52645c133025232d2644c07b00f2346a643c1911d21321605a8ea6990701cc640c2a7009e0a1229ac3670a692e961888ba4815319cc0544c7f8c6a192a630cc21171e0b3c6304c7d89ba0fb263dce7108c5075e16781d7053d31e6229848295332a647cb80f298c70a9c14242d9858e09a215bc2a7050506c615b81b105b2407a16bc52305ae0c2c63183aa985b176c61682fd04c62e3a5a3cb470b6131ce75a847c8d83014c61343d387a61b023aac6230ea931c64bd897d0bb225fa2aac55b0aaa3912637c08300fe08b43d7488987e611cc4444c6d87f20c240f0445b86060d8422d832698d7132c13448cf9b5a233c677436586ca3982091c1230242334a632c6150545318e5e981c303d608ba630c26305f11e3619d878c98bf06fc0fc450f8c5a143a5ffc09717fd2f8e26c8be297e316fc5f84bd38b7e2f4a58dc6770a312b062ea8ac08c1716fc30546978ba21a5a047c0d3011d199e26586668e1f174c58d43e7805a1c3a1f2c3e70cc20f925b5c62316d5317613982710195316e262823698b30144764811498af010c0364c5580a20d22629c1c307612b1e6298b3f0b8e2b1a629c5bd0b822b22628c235046609c40fc4c4f810201fc0b648c185a22302626c07f010a0faa623c11b0905311608d82a2988314a419a8546905f125c253882e8ad715ac30f419383260b7a5bec63b0ae52c6e29581c90a912b9e5be8ae716352eee31e8bba986f05c40b68109186d) (ReplayFast.packedGroup 6 0x2e0228ea70016011475380b50e2e18ec07580b7016602bc0a280d9036a017c2c8856500e600c430f8e7115aa1974330851d0de209e2018c65911d1002e075800b071d003e2ea8bce80170d74022805f07163bbc018801b01b23a9c0a280b5019a1c5c31d8935109a045c00580f9181203ec2938569143201cc1408205021a3aa400783b91b5600d42808d8f1b4217ec2128d1501aa024438e403596e236a42fa81f480170a141c580310036011475380b50e2e2bc414d81170c76017c06c8935109a033405b80b3028a3bbc1ae828d16de029c01a84ff001500d61c580310036011475380b50e2e2bc431d805f036a036449a8145006a07e41e8400b851a002c6da8d651b2236c46d98d17141e00dc0af85e48017145414680ef07fa15ac081818302ae07dc0838d131b4e36946c3800b1ac5041e2868107025e35aa083c2e508061c8415a81a7020e2b620fbcd8d1b2636546cc8d85047a01743b5846f03ed0ff628a82a918c60ff406981f4814f017c022838b0062006c75380b50e2e2bc405b828d16de0a6c08b863b036a036449a80b3028a3bbc1ae88731ce228d42b588ab09f2318c05383fd1b3a19ac6cc43fd87fa36a43358da687fb17ec172896a814f2cb46da8db91b22368c6d88db30a1205ec11f80a6822f011475380b50e2e18ec1c580310036017c06c8935028a045c3bd83fd0ad20a141468bcb07a10ff61c580451d4e02d438b803100be006c31d8935109a187c1fe844f0aa63bbc0228ea717c214541c58ea904f1154e1c58031008a3a9c05a805f00361c5c31d8935109a154c3bd83fd0c3e040c77780451d4e0a340a2872f02d22f8428a8509113524d675380b50c323f6c2b6477b808a3a9c05a87170c76051406c801b00be2134604852700e6043400785d5179608c22a9d02b008a3a9c05b82cf195a02d438b838b0062006c02f80d9028a045c49a83d18c76279c2b682a1109a01cc30e82810ef6119411885d5001d029e02e807d07a20c2403e8da91a26154c0534b718bf607d2475c8eb11f2122c47641578bf6361c2fd8da71ac636346898da50017055c0054b2d87e60fdc1f88e6285373bbc14d8af1024a2cb25b7c63b0ef228645e38b70965b04bc6cb4af185260a1214dceef1af204a46b482931b0103f64e8894304ca25b2018c03104ba24d2018c045036a00c464281e8806318ec07e804513ce2bc42b680730cc2175430e852d006103f614d812901f90a6e596829b1b6e0a346d7429b80be0a641d480f9053631d4057884c965b017c1678b2d075203e414d80af016e32b44264b2d850236ba0bec0f91f5a047a07ecdf51dde37dc1f98c07008a06d402f80d91d4e05146f280af016a0334696871700ee18ec37480ef01f203ec07e8d9b1b8e15ac239817d1bf608fc7a94af193ce06d4022807303ce03640a28ad583f208c2474d02b0461156e6fd8df50ab6377237dc8e90001132e22f8eae840f0ecc3b38f130df6081c2d943c38e7a3c4c134860b07860542120c4cb16dd07d656a8b2d1622122457841af835e09040fa4183992205f40bb81831b853246648817502fe3642648cc911b0933f62ca8c7e99f7188480a4cf98b22279a67bc40d03fd0f1e1e383bb0b61330602f804319812a462368b9509222a42673c07b00ee34ea409c2cb10252a2e5ca8a8b09462c1a507c46f08e236c2205c18d08163bac0158a3693e727cc56185cf141d27ce2e685cb13e533262e685cb126113c620984f0992b32e430e86969837188c2e282d8858307ac16046f780263252258c2d105d61bdc5d143fb9836120a0fbc07909620fec0fb4bad88961b3a598c27d0459067e0cf841a8bef35ec0918d9a81a7034c6f085f71bf1034e2fd85f51bcd02ae06980aa94e32cc4538492199ce29c40cc89208cdb17245d6457f8b0615fa1b4c62f0cd908561b48214994f16f46534b3d8cee2cf23d5c2211da1101679a87aa87a710141e94c8980ee3222655c44b19552a0e30986190ae617a2073c0e719910f9e01383e69493103c524435787ee0d5a3c0ca8515051bbe26c87808797132c1e543d7809e3b4a1c0c04d06220f5c1a5437b83161bba1b9c37306de0d9c1b08cf886e70e041bd837319fd0e0672d838119e90f8e26c85d1085a0ce41f14cefa0320ec2673c19b034a2382670c1b704b1337e2eb878897fb149c45a8bfd0ad91a4e0f281c0826f19dc26d81370d251bee37d83b299b7066420d4b3f8c72112c23e4a958c422a5259ec4db0a2d2cee59d8b3d0bc62cfa59dc5db0bba2cea5e5c52f03f12d162e285db168a182a278c4f10bf92a162538a81892e127c54044a997962a1212dc2a10546096c2544cd985520a0a66bc2ad050522061cf88810b612f762f18bdc99ab0b447fc48bb85020a8a454c3391945229e45d88a90586229a45dc2c9058a22ea566c2cd058e2782191c40b15990c7e191831f13112fbe00b802902290c86014802d173e0d0c1a6431f86420c8c18f897897b3043c08486d4965f014427d432386460c82517c5db17a51bce1fd86f28ec316cc3b082be937f1b8c5ec47098d02073c435409b8092026a2c4c5890af6160c4bc458992f616244df457f8afe270a2c5c709145e2fbc2c58585165d2fbe5178b370a6628bc5f74ccb805a07ba65fc029002a0752037c04500dd1d562df8754994b197c1f64c819902))) (q (q (ReplayFast.packedGroup 6 0x5406a87c30af225ac19d839492d700c42c0845a806300c44dd45f3803615e42a582890bdb14a44b54585816a17ca127c1e9049e08ba06ac0d50c7e24fa06ac58d0b0a272200ac7c30af218ec293801501aa0cec2a58a6d0f8617b400a80d50af20cec1c940d58f8617b400a86a901a929b60228ea702fa146c2b746a98a4e18ec00d8579116a079400583df17fa1aa2005c00b0a951f8e0fe87e2802b15e43e18cbd002a2e52406c5270c76006c2bc8549156619641a28b89101900563e185270c7e006c2bc84a102ca196432d8547134600546208341141e07f413b8001182e10120f3c63b03cd293629383451019079e4f381e7116917b62f687c2937f10244f345ed8c7615e44f388b50812079e0f385ec8f8f1dec3564015802a0d143e389be945f131c2698ab48f8f15e4620801b0a8e187430c86150f8d204e409800088ef18f4623418b831611da507c2b718c604341de49c18c7a112c43849bf803615e42a78549068a13c24d1c06f185e153a4b5c52b0ef524d608f82a092530c1c6044927892e127c56748e9893e125c568410b865a042a453c5cb18d51f8645387e1058e0b344e948d38896121a461cb75162522f615382b719060a7a3fdc7fb054522ae26288fc90e3187c32d8464909b0b2c4614813800e1012406c3270dc1002e0058392878700641e147fb851e3cc408f47e78c3a14b43bd84648fc7000414680648ef7044c3bd47e18596229a3eecca908c91f46655834b17591f1e1eb84688f8718fc64e87d10c7a1f1c2c3863f003615e43ee8183093e1f0c4cd47dd8f8e161c3eac4a513751f463e385870f9f125c4d247cb854e08423e3c63f193a18fc0c187210ebe18f400d85790f7a1f0e26b85a519562554196811b005e15ac39747bd893e26523dbc7af17de1ece08d81068f5b125c585477b821a00ba3b5c4d10986244a3afc49713451ce636689c08e5f07945be4721894a26d2389c0f905451c266088bc48e0b0b7406546f18596327a374c32701851b5604b84e102d91b1e0f68a2e8d8319e474446bd8cee0bf20a1c5db028504de3b9813716791aae311875e8d4f133467d468180a60c9a302c871097515a622585688acf0c9c232456388d20a241e2c44f089a07340e3802e831f159c2b1818e87770f1430283c107763532302ce3b0792353a1e2cd511c920f1471e45fb8d7a14722faca97092e2a1a2f7c5a10ae5156611785590465179630e857681232fbc144401180220242083c011020d00de008803687af00441eb437b80220dea09bc011026d15f6008870886430044190457580221a9a2b5c0110da915a60088bda8ab700445ec4553802226fa286c0110dd1142600886c089f300443f044f180221a02237c01118f510ee0088c5c884b004460644178022309a201c011186d0ff60088c1287cf0044406410b8022042a1a1c01106850f7e00887fa87a3004435543c380220f9a12fc01104bd0ef60088e8a819700440654365802239d2017c011005d0c9e0088e7085df0b2c0cc82ee85af175404b823282871a342e282d70bfd05060a081431e510c0e0cc881285e7099449742e595222a2a061c3311dbd0186008810f179101560f28bea803f03e408f401180c2004466b80548023015403082ad124e01540308675050a007c33084d7002102a6181832680c31f9c06187e700c22e74054849f0f8d02a63f384d70152125c3e5406180c21f8c24b87cb0e0a286427183df15361f520fac5d101ad030e25287ce8183172c62d40b18cee0bfa054c7f70aea166200fc055003e030405886630e720bfa031c2f30cc5017e3178cc280ab015402f80630faa030c054806300aa017c3ea849701871f9c2c987bc81531f2c03087051432138c1b24063815203040318571018617b2054c7d500bf02a43e8805f03ea03042a880c30bde0b942bd87e285cb018c2ad405f818202c413e81f50f6e018402f8b9d0fc6326c1cb862d0bba15ec2e282e509e107d61e887e7173a07d45f1892683eb2e743e180a90fa21f8c3db85790fba07d416187b283eb1714311805f0bb20f0c3ac85fd08260e4418e8ae3077a07d2054c3d100aa02a43de85950fcd02a61e887e7173a017c1ca833b06720e5c05880c3087602a43e3848d0f950f4645e86290fc616041d9876f073a1d9c78983fd07a21eb40e785d3045e07ac43e87dc87a30f443e843fd8f6e018402f826519361a3a1e8c7e300aa1ef45b087670e7a14842be8a4d063a14cc31f855100be16641ca43c7812e175411a401d8c661922008c01f003a00443598114874f135c289438b898e0b621b2c06307be2d4c2bc8cde862f0b1416388b8842b085468383651ccd085638982151a050ad62ca833b0c8a197432f86c685370f1c2fe420d8b8e105a0fbc52b036a15220fac60b074e2fc20d3c91109d624220c1c18317da24a44e1418393a2234c4c0417d801601ba0afc07700fa34820abc5db0c09045e5f08514820f18f42418a190c3600da081ca6509d629b2077c07b00ee01f469e40d58c7e09e2053c4d708d502467388468806f2eec65a40318932266a005c045036a03647538145015e02d438b863b00160a4c01b85910aca01cc142803102fa083466040378526011475380b50e2e18ec05781b500be0a1407c817d005e24d4106400b808a3a9c05a871717ae002a01ac3170dc5) (ReplayFast.packedGroup 6 0x2141938b0b039e42b474e863b0ad900363ed800d175202c202fc05f12f902c605881c7039e2c0400e85a110f200741bf82e48663118419887370ef521e621a83d910f100363ed8ba916020034369861b0d9d00363ed81cd038e2c04593800d00fe0eee19384630cbe0bfa006c1cf003a16840c181cd038e070c596823101060c9c231800d059e0eec1ba805e964f2c0421a84dd189a03523edc1cd038e073c1388273164e1f6a43cc3310e6e2c123edc7db030603c443c44a3972a128a43ccb0118c60f0c086877b1d7a02e443c873e965b13741f54b27839e168400ec6750039285e0288546931701441a647fb809e3ae430f83d70a5207521ddc3bb13151e0e1f68420803300ac00c8114892b10d43c18ace84ff18ec14f82dd0c761fea02fc97f12e6017c4bc421584fe08521c1c40505f107ce04f81f286fb12544d34377942e33c2008c1cb03a600421b5c36b1cd90dd61be837707060dd4674437799e20ddc71f4b17961a13ac58e4b07962213ac59346e58dca2c5a251c4a3092a2c1a145c74b00de0a2a58bccf11c9a0dac7224a5597aa2952585c52d0a5e2c163bd8284960312a433b8ed70f012bde4c6839f13652bc62c189ca95b7162c2cb8e52955f07b44fd4a5b89a2130c48d4a55960a13ac5cd4a3385060a140278ea48aaf391c70a85571ca50df67268ced06fa38f2481cadf098e240a476c4f110d90af615e83b291b72aac26388ec918b125c55748bf917e134c26288c4917f28cc26388be91ab236c52a84c711a9225e44c84c3112d23fe39e8f130c162ed45f8476b8ed62b6c26388fe8a13226c26389a883b30f1c3ff81d90d3a06dc5a585088e9f129424f8a5a8c1f020c03f874e875b1cf433883ad0c1e0ed2571c08300fe08ca34bc5230e0e1a5c51348db89a6131446d491d9626131c48e4ad5816a07e2568c0410b5208d2113c523075a2d6c1134acf8b1a0ef41a14acb814e28d455cc1c705112ad62e889c7194529c626b87f694df16fc54a49e79006325465c834113ce328251cc909098e2bca512c1cf0676286a176c52702c9065e0cb82ec944301bc50ec74b0511213624b884c925307b42f18bd28e8324a408a44258e8e174c212469783860c742db4425975e109220ac74113de1a5c2f684149437203c35c857c8f8f1d1c2e98c410e1e1f1a46cc8d903322d3c537417b804a05ea121c0df04850d0e2c683428fc705bc3f147d38b222d7a31cc5910c711a260b787d280ab14bc02a44cb8b2a1a22189c3130995278e32d8c288b1b14a42c6415f80f2057a490c659110308d4323c1df046515763cc86468a6b16f45a343218b8222020bdc017064103760bd855c814b037405244b5898a12d2121c3f30a6906c612181b08afb1d1c2be43fd87fa0a0a2dbc2d70b6e2ffa46fc9210b7e23640cc8b4f14e1236646f81a51239213646c884d1439275e4eb89e3058a286a4ebc2c90586275a46ec8dd058e288250ec8d91439238624f8497147123364668a25058e23822f2c6170bc9233616582c311990d3e028834e954f2e8c0a1876c95431ae45e64a978c3e108c22f8c54952328d4367401185020042191c0010646121a47dc8fb098e2b2a545c4c1099a244a540c265203528d619e832d0ef60c9c51a4a23802a2a52235c46308d611343bd46c38d86223c166892a91932a0446482cb14452a0616182c711bd002e2938bb70842002c206857086d3176c1b44a6d893e12944c94a41892e2a824f3c10d13bb11341de47e3822219ec5c381d30fc526fe4438655110509765af825d0a362d724d1c49f133522ae51f88ab09a6131c55148f591ea2254262889891eb134c263898491d723ac48084cf11e923ae26884d3154d22ae51f88ab11d509765af863904ba3fa24c3c89d09a62622461cb4d1185232e57b84e7160122ce46588b3058e2772465c2cd058a232a4a0c061051123de0308284848309044c384cd11291e9e14187a70509228624b8a408f4f32fc3d340d3947e034a31cc6391169227e4c584d311412036517889e8fc7072c19347d389be044461c867b08ca113c1de47c3892e25ca3c6c5d50a75157e2af88f7098a24622afc4d3098e2ae213fc55f04fe33d41ba8cfe8dcb303c67683711c8516be45182cd128111265f384490b5d1b0e16382c511191aa60e7854e8cdf03e4372458d86662c5a072c233045e039404d424f84aa093a2a3cc090229114e01784f117750e56229847681ab0c9c23140158f8615e400a858d09ae151c06a86c30fa60cec32e83950ae71474219841e8a8f1f0c2c6801b0a8e19644fc844d089e0ef440645478f86149c31d801b0af21e346208547134615cc1a081e50fc629322c6c58d093e19ba2c6c58d0f86005432e86610af218ec0f389bf17fa144a2c6c7c3002a1634354898e8b1b1f0c2bc8a1f0036149c65e89a313ce0f9c507858d1501283e4cd848b1349279e615814f13ce1634497897d03da251a4f3cf5f12811aa631d85790d52279c45a842b21a119be4cb858113350efe36683bf0cdd263e24f896b892e263a2f9c49f094e25c2069c98309a6225a00ac7c3002a03544b5833b0be6074c00d81cb064e034c140846681a7005406a87c312d60cec2f981d314da3a9c07580d90bd20844507830f1bda034c1df4a0f803615e450782ff0cba3102543c5d3181525ae00a896a94db)) (q (ReplayFast.packedGroup 6 0x18fc14480510e8e00543e38091022a03e4083862707661d94572812d8c7e2384474812d13ca2962004c009056e19ec00a8251093e26644cd895f174224ca176c5290a562502004c2b70fc2002400a8897152a094624f89f68013325400482510a4e2acc2c8854d0cb2197433082ed06da2e52128c415056e325400a87e10c4e0adc5d18a950eca227c572883d077d002619d8c2f192a0adc004863b0a4e2e0c12886c280130cec00a8ba30eca2b943b38f13056e1f8464a863f04ee10542cf85e9152a203444f85250bc61c442d98e05001238d241ec83d117d1b0e54b828884a300041288c3281a7034c36140358212071c030850d006a2ffa48dc0b3178508b6211816a83bf020c00d807f123503962e98bef045a077c072422d97de2a1c11689dd95aa026a3a0c5d10a4e285c2a6422d845e08b42e980490e81262e041807f015e02ec59849579972325440189dc9237082c637427b8ba209ec2a448e591ca280246ac14501b208c21a7c423069d06be7c881ae901f23544d3849113790226452898d0112250a36ecac3163a0e7c59a427b9656167a0b5ceb904f5027655c802e8097137c34486dd02e2012c0598eeb02d5012e04e804b0cf51b7665f880e8933252c24c894e869f0d3c36e82888f8f28942cf87c691f3255c48d84c511f1255e26984c7157524962c88cbc91431294450491d8b92171449d475583da1d52221c445088523fe25288fe921309c41b2851c920b172c55449038506071c58248ff892e2422361c6c319f52396252849713f9235625284971341225e44b84c709a22642468c497160522e6545891c9163044c2b4487990f223941638a288eb717243ad4807900e16fc52743eb86320faa457c0af00d91176311845c915b0c7436748a38e8e13c243cc2cb058623421b6c51717c20db428e4335866a1dea22ac42308a91ba608986e90ef520f616888d48beb1734456450f8c7e129c2fa40d5821a044c017842301a9075e54c81d70a1d20de18a8530906b182427948338bfa104c47f48319206134426189188be717cc392c4d1098e27d22f9c8af098622c20d2c5f31062069449245f78bee27ac2fb8724906317cc472482d866e31f23fdca9d14fe0e7c546477f993e1bd23adc2c90eb504b65078c00824704b40918cb28e6f1dfc39b47db8032262a3dbc5a501611e0e26184d1120d1dfe16282c914511cde4f082c313d50dc672c8e5506e233ca394caef155e28f2384caeb15d115b62b68709166d1c9616588b88e1317142e58ac88da7333c117468194b62b8426389048cc71ff40f688168bef0b3416488e48be7066c0cc8a728adb171c2e28ac28a8f0c9c54844ff8ce61922279c62316ad10ee59d8e50870704cc6f542fb893e2902172c65f02d9049e6788deb024e36ba107c497094a2ab2006c2a70019059662f822c801b0a2c153800d026e003415382111daa128202fc283038e23da006c2a7001a083c52b816505060bec153816505060a14027820f0cee003452b82e507060cc40e5873500be184c30d8ea509050bee0e7833082cb083c33b82a7001a0adc0b2863d1cf6073c17d87af146631e217dcaa1175905961078677054e0bec17c800d0c7a320463182b708760a8c0da84f3182a149c0b2854689e70adc006863d054e083c21d8c83054510ee00682b70c7a3204519844b175a21b475c853f03a90bee1078677054e003417d82dd09fe18f46408c63056e1ebc2a38a3300460a8c39485271d561e9c279843a89ff135c5d684ff17e6198a02fc05f175913fe26b84fe841f0a9c032820e8967196c32c8001195a1e0a198c5a10965083e15b85f3039e083c2ea800d0c7a320463182a7066213ec3db807f0ada1cda198c2b70be6071c10785d5001a318c22583311dbd17ce0068c8118c60adc10782a70c7a17cc5198a190a8d17ce225810d1d721fec40181d48adb021405780bd107a0f9218bc317159a23421b5ce6906d63422107c2a7001a083c21a856d0b3e0dfc4ba897f12de25dc4f8897c8adb00346408c63054e15b421a886d05da2c2c2d0837f106220d441b882d13e220ca2b6c11500461eda107c675040505de1078a0882eb05d40bb80f51e0e403227fc51d0a2e03b41b6c407087107ce2f98980825b17dc09681271ad9027e04f836d03e512ce0c180f089532bc44e844a385021a8a224c4630cc21532006c00d08920ab409b8285022212a2224c00d0da612cc25184ff001a0a0405886770db61122259c00d0cf61e02251c4ff001a15b425183470dee12cc088867b0d021192369c137016115b6344878089ff00345cc878084ff0a9c641827e8947137c27083468247048c66343bb802a26021c5c981094a25da17fc2cd152908a6451862113620e2c4ab40d582260352006c2a705160adc1dd8b010452135c631810d001a150c2a28335077a190400d80f0801b2c040068229077619dc76b85a109ae1dfc641818304fe03c42f4864107b60dfc17f43bb960208a433b86cf0c2e113430e861b09ae0a1408681130e121c940da82dd1d7a13fc28b42ff98e22b6a172cf9305fd08a676a80b080bf0cd4582400d856e2c04172800d039e070c2cd864d0b1603c4369822918760b3c02f837d894e0df2172c00d039e166c3cc80b189460b92006c00d160202c458081c7039a02145828311077502c613881c7039a) (q (ReplayFast.packedGroup 6 0x2042f283430c8606ea2f2c5e50db61b5407d80810fc60ccc21e8bfe8bcb1b6c36a80fb05da1ffc2a6d0431dd510f65288eea85db109417681bb0b2a0032176c085015e02f43b9869d17fe0ce421e41bb812e174c0e786ad14ba109454382d705da15340878339066600342cf802f10d606ec84589e30bca1b82279cc9d09e50e7e26f81110ac5055e1cf8156836f0a9c15b81b72052308c17b48c78a9a196430f48bf81e62952458c18506c205ca457c00d0cf122b60e780088d871b0c14248a783860ada451c0151459222e2de801517710f7e30b83de8027004c457486594a60b4451847e383a20724017474992da0b444ac41ab847606aa325c65d19490f4632e827720860f44119404d80a6013444043e997a215da095c07f010a0fa2094c1290256334a2d1c92500190e2e3128b6883e70cec3f1413183e604c44bb838b0c96124431a8972871704c44bb849112e60e2c3df8bf909fe080c225865f08c611942cd87dd185e1cfc07c856889ff126c4b8438b8b1e25ec4bf85dd0bd237b20f9c38b026313fc0f9898102621efc5fc80151bd61f0c2258bad16fe29342d04131826213fe3a7859f127e37aa098c131150a26040f9c63309fd04c652b81f2824b04c42d18125025e32da2d1c1311455077e3a481de81db09dc2d180ed10c921ae0648f6a90cb032454f484d8ce639ea2c4c31903fd15fe2bf8589139120f62e88e7880af015c02e8cea887717a427b8ae7087520d600a8c208cc7198c44548339d4e05f477a829e90530a1402781cb03ea0f9a406c59d0b16082a3f3c5a30ffd111e4e589cf0a4a111a1bec37d13011f1e0e782828f8b18dc2648285021a047c14145298f8e1f1436741f58c3a186429481f48f3316543cc41f58c7a07d401747c78ba614ac0e4854c8f8b187455f83268ec718f46224447934e26344d98447139d1d3e31b84fe8b0710b42e88339170a3a8a106c583041919fe292867e8e8f138461845598ab205223a0cc9d0b3203f413b87108e27043445847118bd21c42323c63b0c8d1c4659d8e348d6b229416389588ceb188c45345758c6e13fc05e80b90aea13f45a04575804a19d431b85748ceb19d463144c98e220a1435a81c7050513062608993098626a2260c4c1099114d65a288650a6919d631b86750f32003410185930d691c4636c86c3050e1c2665f811f978a3bdc38b82a1018a047a36cc283050a043c084807317891b0e5f786b58d6a30543898bc48d6b0a8414f8b6b003d1a4e54c89968c6315ec31844ed863207f2272c5e3174d0d4e1a984ec88cf13941a584668c6317743b144e98c6217742748ba68ce306fc369464796ce03e45e24605810601fc1184575804602e43c28934854718f414181c7050a006451985751dee0a8a1d2c7850aca0e922d9c1e5178911be2e285db1065009e0098027069a3132085c10b08dd169e04b85d5001a19dc73d89e3179d15f633b86ee8ab3290c0a944f9a0de13e4856869c8a73197417e42078c4e176c10345098a1213345bc44b189621304263892289632c642668918891f123c569445b88b60adc00484b11191116e00484b1130e005422d8a94896312c429c82b7109914e62588015056e15642be85388b0b0c74602457d88960b2c16188cd0c4e1c1c45684a5118d15662ac82b70962129446e4049809222022acc4b1002a0adc29c8bad063a3014466453989620adc24f86d8888f13ac22344ed864a0ed2258c4ed112a13b415b801512ba25240cc84b089db13b426284d3113113b62e58a22875b04141d644cb8a5e1a4a212c1cf0849030e22680c2856b132c15a442b8cae196c27b851d085a2edc000842b09d9050603c8140840f170c103400b8b22002a0c7c63b031d14562de8c2c8a0b131c30244b581be1f1224cc52f0fcd05c60b68efb02e1111e22384b488f71294468447782120a2222dc009148d105641a8cfa841b1774106425b858a12620fac11b04b5012602481f4880b032477143df83ca0a921dfc5bd17710d162258477068a23b2178c00105e20192045c1ef011620ea1b6cc2500010d26253849711cd09f619d827b8b222aca12ac0e9046909362e98234849314142fe412d894e125c54440cb849220a2018c18d0195002615b80090e8e026c176886b084a19ec31f8283175e093401885910c76169c1a487810c360c4412840318c7e002404d824d05120414141874705da21ac18e8a5d084a19ec2e980150b3e0f7c1c38ba30ece1d943388f1315ca04b46128251088209540e0827b03d600c422d874f154a21f44f283b51475095612a81e30ab109ee31e81c103f6145423d81930549094631e861f0906093e1478000849b2ebc3a382ed10d629742708097078e09ec16b89e302da093413e855301661b2a0fac9dd0da503960a283908137002404d886b0a560a242e985270c2a186430e8a1b002a093c62880490afa03940fa849f01f21c243c484e309022b62127c5d3049e0a240728251054a03e408a80490c8e2a1a04dc0090136003451280910ba60cfc19c86d318a216140fc409b8c7e002414480510ba6026c30c86150a4e228c29587c701f2093c07282a504a3135461185390159026e0048289197609442c8874b06da325422f8b8313f2000400384d5013610121b6c2890e96024462c863b0e82248435a80011846001c05642518012) (ReplayFast.packedGroup 6 0x1efc0e5813103b623dc006895b039e24bc1648177057225c40dd858d12de133c2e782b1073a053413641db855205da0ddc13102ee189415c8970830333640bb4131912605dc0c082a902610606006819912b505de4c0814312de00344ad897d0b8205dc44982cb09a6288a0bbc14312de25f42e08981002a00340bb81c3022e1d9c39e8a2712f222b40a68bb912fd05de0a1897d1302005400489790c4e1c1c33d831e828700344c08143077624bc4bf814d0301050e4ad814311260b2c4c088ad02ee25e20a1c981037617540628979002a045c3b6897f028625f20ddc92f1302053400a897f030317245dc897c82ff16fc34b4177801a14cc0c1898112fe171454a81771126131c4ba4177928e256c5d1876f073a06040a6901a82d303841fa81ba822f00545d14099866e14dc21686ef0c96045c04c41599286129c497414d92fe0bcc4ad40338bd21d0459d8711040a38146848e1903560acc019413590d63232066c2cd019903ae2c78cbc81d317742c08b8e81cb148c22e403d8b2a00f2003c58f000d038e21680e51d45037654e8a7f0ff62d92068c617089e047a067c5c31529033626985cf046d02f61a083370b3902ce567834c8153176c27085d50425023e0f681db0e31023600a8706810f066453240698c520af42b0401d855618dc00682b7003a28343cc870880b313fc4bb405780ae18e4034804700ca20a402b86390fb2001404780bd0176015c31c85f080af011c236835d010e154402b808d0102020c03f8085003635546788e211c9639146ec80cf06aa0fe43858f7d0d5e01646d782991c6e05fc3da408d810e149c034804700ca0f9a043c069008e1c5c05d8065105101a64548009007a2b1c03489cf13a226344a1825d1396021c2a786610fee267457b815106162564162838a810f00f4454800904ba272c034833b133a2634267831d139e27442ec8525136602a457b84450642021c0448151026a1d3439383b5020a05a2034c03d1152002445b8cbb0ba60c7419f833b0a4e272c034808d084a1b4a054cac7139e27444c68af70bb20d442d8408d810e2b1c0f589cf13a226344ce887d099e1d441948af7079901a62e9870f1101011e01e80a90012011c041807f00d2174c1194069803601fc041873504161ff2023c0a9028a01a402380e9049a0cbc45480b703fe0e24004803d0a361f4c04682b701f9023659d8d4b1c6638c41e0898c80d301a4054854b04f6187430c86150a5602341448043083e114c08d80b519321354152408d81520ada034c0a9001200f403480b30a96153c13d88b70a562ce42428c1518760232059c069028a02a44548009007a0e2419f804701d2093410080b30cba19845d4851d01fa389c7008e1b02ee3512059c549143e07dc0fa40698152002401e863900d23a9c021828880d301a44e540a9808a3a9c05480eb071d02a605480451d4e02bc19783bc81530114059406980d202a2059c02300521eca054c005011f15542ab408d967603f4715403d855231fa01dc3d9086e135c1a340059bb600140998cdd0076367c090841f1af900ee01d812f1af900ee0998cdd075200166ed825f1c1a038c699808f0492384401d8e0b000a0ee41e08ba51c1d00161248e1107e6376c0718d3302b202cc121871f0e3a3df47d080d11afa00f400281e108da11cc129403d81c634cc06e8dda8077376c0718d3302b2092470880cd079200ec121871f0e3a3df43818fa1111202a401e808d1b3e115c6be815510b5037606680b301a20534046408f8492384470985071c2638341358d331bb601dc02e82491c220fd40ac80cd016e023c06e871b0559023e11082491c220fd40ac813319ba03a470482391c0e0afc38f871d1efa1b147d0808f1c1e0c241e08c6d0de611e46e48f071b3d023e1248e11047e023c6708dfc847f0ee41e4823e857f05641248e11019a02dc156c41d07720f042108e0e847f382c1888cf68443385411f8e0901d2088211fc07700ba09247088159047e17e425a8dda84d7376c071825f826633720acc2491c220d9c706414d9afa05540ac814d1b91094e00f8d9e849303ac110ccdd0266376a10dc6230b8a099a109c523012e1afc209853483b7176c3278653057e1d841c686090f1e1b320cac64f0bb609245c9401d855a00720c0cba305a21d9c3b786eb073a1b541748263026a0b043ff40f78baa1b02065c0cb04a613e2065c3c719c21ffa056c6130552336441980648157098c0564093877a026a01cc6370552080c26440078c661912001c6190006073c65d40038cb603141dc85d3040a084c81580030392086c2a18221184609641f6830d03b606147bc8173191e054c07b81b3080200ec13580aa8007084c81580c5004202fc30c86130c360ee42e98205118e0ce41998ad1191e05240a5805b012608d407b800700720f3c8538003033a06cc0c080ca812740ac0a5805b01060ee4102814701260f7410e8001032a06740a983f101c208ec17681b304be06140d183090de606045ac42ed8bf20d5c39189b08427186456080c50ba6073c11986df015a051c2d4800682eb05d409f41bb842611d2062c09705da1b6c36a80fb03762e043a38f1f183e031406384b303f21f9a0ddc1bb0cae1b6c36a80fb01020d0c3f1833306322ffa1a1c6db0daa03ec176854d078d06ee36d86d501f6))))) (q (q (q (ReplayFast.packedGroup 6 0x21b428f85e91676166464e856d09da23e473588790d561b7205ec033008214dc31e844b0cc2196c0b440418a6e04cc31e844b0d3604b435189c117be198432d833d072a2b8c2b4818680670a24099804d0c7a112c02086590baa21b40198edd017a165c2988423175a10d43a580dc817b0034020865913161c4a019c0410baa1964099844b00661b8c5b987d1086a02f42b8851b18ae037610a8058817b04cc02685a0806704cc020804d0baa162c2cb8111001a1d2c2f4845b0066272c59d80ed06d60372020c6b9017a010450c886c80830104099804d0661050e22583950aa502f65718133009a18f4225811b0362014402081c90846154c1a5802f037e0b5c11980e7017a0dfc0a141c9834e0c4463941b1889606c432d84628363094c5d6804d0c7a112c0b488af0f1905a60b48048834f093c03241338d5a04cc43685d3039e2b8c2f641338cb61fdc30c8abf0006112c2318b83026501b6128806c82670004225813300db019477a806c82671864128404d889604cc0268341034e195c30c8203170609420d3c04d0ba604cc436853f15c60d12026c04d0d36112c3ee863d015a0aa466c857501a90136099863d0896198432f865b09ba137c230886d0846061c5bf8a79009a119a0c3c53102d605a600b86708267169432f8ed68083010412a806c825b0cb4351412986ea0162061c1290185042e0be80648107006c03f808301020aec3b887ee81c7006c042808301020aec3e68e4a8187331c0998d9a8127150c37f408d811a005431f898f0186024c07187210d1222b447f88e50b860bfa071c10b131e038c00484d701261a2445681cb03a604b423286a1105e0c9a096c651002a0a042d787e10bb619dc630410b931e038c049808d002a2a542de812d06761b3c22788ad12ae27ba071c0930186023400a80e3152a16f43d640e38186129c3e1898f01c623245fa823881c7005406180930cee14543d64093931e11ec25387c30186024c19d86cf089e1134004849710b20ef2061c08d002a030c0718497152a171458740e38186129c3e1847b131e125c328801517461d9c39e80e314c60b2c113890c81c721643288015056e089c124890d038e0b344ff40c3821608144c780e309ae030c291808d002a188453786271746176c1df875d0ece1d9441a873d1e26076c0c382e30362329a085c0c3011a082400a808d131e030c07184d70b7e2a5424b80150c42189c5d185db0ece1d9441a89d90e7a0abc0ed40e38186023431f80e304122392071c0c30a4616fc04680150c4e2e8c51185db0e0e1d9c3b680e31e261a34054829b041d038e47f82c71141030e29185bf131e005406186271cfe070c33d82b711c5030e2df808d1445024e24b8b08811b042c0b480e3098a030c049849715622e6418e86270119042e085809301862fd425387c282d3030c085809302d22fd4344850e82d3030c049868901c6131446240e381c6024c00a862707661d9c39e80c302d219f45134169892e2be2071c0c301261a2424b8af48187300c26282fb0186042c31f89270f02174407140c397ee00544b584591809024e00a809302d2030c24581a7018618ac1d987670e7a289c291876d0d1a18fc45584bf1062081c23785d50be5069e56e84c7120105a624b8653034e072426384a7109e214c0b48afa8393069c049810b002a241c26288db069221cc04c890f0baa2a9a049c49701860724483890b098a024c46d41c98186134c2638aab01262bd2061c78311f5024e06188031972113c04941a7921a131c57c410b82162e5426084a5092e2bcc26286c9041d042e08580150f12245c2ed84b08217194c28181a704be130431f826b0b6a09b446180090392074408580b084db09ac55e84c10c9e148c33e88a284d7097c28184c1097e005406280970baa030c24b8a8f16a21614581425f802a2a4c281825f04d6253c375849709822bcc58184ab187a1f2c530426b8a06194c0d3c917034e28e4263849310c621840b48a5484bf2e4450140dd90ca037212ecc491d19094e0b7839e849b054c00182768493135c51a846a8487172c39e84cf064a0eb4677423f838e08d211ec1cf19b105a62de80151746189c2ed888b14461db43538c210f1208f4269868d02d217f211cc16f02222b2c02542298b8a026a113cb990222217a110c5870135038e19c80e2842f135c5f2421385521f1204dc21701362692098c8290a4e0f9a04dc21313a218dc154809b13761f943248cd90cae197c5d9813101ab112c75c80d4842f026c24889ba8427026c3ea400b9692002a105c35d0afd07de19d852883eb161c3c8414d859205320f0c52f0e5d076e2df822683770bd4484418188a2120a0a6c5c9042d026e0a68bfb013505360a681810e9e27420c0c9a30422053615489d1029a268a0bbc1c70acd053615487010f9e274204dc9d1134627443e789d10136270c08b87670e7a005431389cd144e1c1c0e1831d08b62eb426e85370f6d026e4e8811701361d9c73782288263126c4cd405992fe06040e1814d12f204c40bb87bf0c6e0ae41548bb300de25c40eb8105021e0424032897b0aa6110402c86d9006a25bc267835312f901660bb82a902620ae452b8058829b05dc66c817702620ae4006895b0376073c49781db03c215e42a0858f12fe053413b8c4b0d661304638875a83c3) (ReplayFast.packedGroup 6 0xac36b8637017e01d403c8077176604241548cd91a3a0c641de87aa818f00ac36b807900f60aa46e540b780ee01ec443814d104d00ae05b802b018e03760b38bb2818f01dc03d82a91a6d02de06e802b805602dc0f881ef01922d0a05bc07900f63744644802b07a6373c283807900ee01ec411894f0fe61ac437680db029a21ea015c0c7016e00ac0af807700fa01ec69e80e31aae13541bd40e380fa00ac03b80b701c603ec6ae40e3816e00ac0af8f07024611fc05b807700fa00ac0af818b1aae3c1c68c81231ab611c407140fb824604ca063c0b7005601dc03e807b1a7a03240af80c7027500ae01580c9018e103416f8155028500ae09180b702b6050c644807700f6062c69c80fb0ffe410c01540fb80f601dc6448f071a2234fc5c6812919ce11e4071402b9dd600ac07d86db03fd050e05b8c8900ee01ec5c6814320461ffc31b84ec828702dc091814282b7429c528868302ab037409180b700f201dc69181551a49048e05b8eb30246031c0c6819102be1b541fd84f6824702dc2f58eb300fa01dc5cb815f1dd629dc014861f09fa01dc03e807b1a7a03242078bcb02461f5a0aac66b1a3d050e03b807b1a8634fc3358d38826719ac6ad4123831207a469a40e3903e0b4440240b780f201f403d8123012e038c05b882b102a01e403d86b10dda0e34173878f19aa04cc333885d1d9e126c4254133812e038a096c8210d622022094cf070c6a121c2c480c70d95048e411887710f61a543a9838d0d62253a05bc07900fa01dc03d83cb0e2a3ec405b80ef90221ac441340e380f201f403d8819108220fc34a8753071a1ac440040a580f201f403d80e302461acc052822501de37340b38d7f025e377a077c1230ce62e0426d8128814b19cc0918b8109b6029407786730251029633984db0a2e01dc03e812d02be048c3598223043e351c102850102aa04cc6ab80a51a5504ce53b82570c6e0592096c4db01ba05b2094cbbd176e144a091c07d00ee01ec05f8123171a03745cb4123817e307c04b8123184607e400080c90841048e05f8f0700fa01ec5e08c3f07fe102c62140e38ce601f403b807b01c602fc7f98b8d187e3c6c205851881c72ecc33981230dde038a091c1230222043c359807d00ee01ec0948347069a0f541f08ccb1a7904a62a28cd8824704440918059093a1f22091c4db0ce615cc071842d0721038e33984db021e04242fd816d16ee145a06ecb4b087902f601080be81733b543f440b780fa01dc03d83cb0d221a52057c4f71196393a011c0230056240c65f40858026084a03fc2c3129501b603f80850f9602bc04281170ece1cf400a807f00da173410285330c42116c0e1868707620c740068c63054e320c05b80410c8d02de45988f318d6247a057c08500fe01b4057800d0a6e23fa057c0850f9601fa042c07f0b9a021400a81170ece1cf411340858b9a189c00a82050fc233ec0368891022e1d94572806d1136223c28189da80ff096c00a84c100df173454a406d8b9a01b4166801503862a540aa84cd056e0c3c4b181170ede0e74347809a80db005416685cd082a13345d187670e7a289c4dc404d82c21cac25b40498c3e20dc231403385b61c12009c44b0c7a04cc01980130a6e010419680490c3221c40fe800100da18f477b88bb00a618f4026406d80a618f43bc804d83920a3c4194049806604cc00980410c7a112c75c822d0ef2046c286801b015e014c1968ebd167e138c08e886d009a13f43bb8281095a01241c3838319e1012600d863d072e159414f82cf08221faa020c63d08962eb42d286a30cb6013c75c804102d611f40c08ebf190e12b41c8404188961de459f86e30236047475e84fc8027004c0198133009a18f42258049008208b2024c253002600cc099804d0c7a112c006804110da08b428f8bad0092070c2c5859d010a37aa024c44b0c7a04cc0198013009a010411684a28083162c2ce806f01e1004e01981cd00da01fc0098763050200ca009c0410c7a004c3c6807f00da046c15285d509ba1d8c031804880ff010400985d509ba112c371863d00663ae42b48ebd015e04ac422860e8027112c02086e30c7a00cc75c8133009a1f441a5807f08d204341eb8ebd015e10dc1eb8013050216840944085834a236446f88a280ff112c02086e300da00cc31e866100fe04341eb8281017218140069021053d01fe020844b0dc604cc1a586a280db112c31e813300660104371886d0aca01b426e807f009a15940be82850526060c091407f9d720a04582800d0f0a038a036c04110da1594019844b001a01b42348713050201fc04287850b56038a036c0410066112c0998b6d001a1b8c1a585d51d3e01243078712809301343bb8678808300cc099804d0896196c0378065008201241408468808300cc225865b00de01940208281051a32b423440418066112c32d804d026601040378065005a186432c863d0aee40bc12c828104621ddc23483811492069c46940418896196c5b686190082012460e8a3700d9012630c863d016e056c03285ef051a0a4c19140418cb6112c5d68469008202dc62b8c18808318f460e8a3711ae234c03781a680673b3c0198041056e14dc225845b017a118c3ee831d0506012406e898b0285012631e865900921b4c5c181fb0002064c147848081bb013429b81330c7a)) (q (ReplayFast.packedGroup 6 0xa0405c4077985e00a400180b5016e0a3c00680770a7e02e600485e916761d241b84077805202dc1448c2f000602d4149807702021ab414b81cb02ba143205bcc2f0052000c05a80b706ed02d6154864d0dca125407c8bb28053167c2a18cd8802f1d5c1444003817a0aa400b859f002e036c05e82a90c7600a414480b5198a07942b28002805b108c016400380a200342d0898b066a000c604845308a902d6154800d0c760a342d084050a4e3f742bb402d8ef62cba014c00d04ee038c05e80db002e00a4084867b00a218ec2bc82a9185e00340168423165e27e400487eb0e6e018441d83df0bae0b3c07e809b12da2b145d8402d8c3615640168cc48053014431d82a9185e003401480b50fb6316408a80090a4e302407e824c816b014431d810d08be00b415287850ab2154a016c63b03ca08042b284171962187a014c00d04ed005e00b8c2f0185006e2118cbd05122cbc5b9877b0baa2b8a00bc01703c2036c05e8c2f003600a465e828900a200b43ed837f021a117c07389210aa500b61448051197a078431d867b08ee156c27d841716fa0a340004029802a005c31d80db017a0aa4617800d01c6060c13b80fd143e149c0a985d1152d005e06d80bd055230bc006837f002e1e14148802902f61e040838051024900a60168955005100b600687850512014408684f1005900a633d80e7185e0ebc409861f06260a2200bcc2f06fe036c05e82a901c6005c15285110c2a03ac012802901ba02d406480b9005903ae3c0800d0cf6077c374845b06f903760e0802d0e1e07c2016cc2f01b9005e0718c2f06fe02f414a80eb03d2009401681bd002e117c30f83af000103ae05e80e3052a014415480bb0192078c656810708461dec3c040e381b60a2206ec58b0185036e61780bd05020492063c4af089602343a040bf80a6003401286f703aa175430740bd985e1cfa05ccacf087102de00a84a8816720340ac40178052005c0598b9e814b129c07e40038ba6000c1b640a1833606645334087930a0c944c8407b977e24da018c4070061013626380130fd6002c09e804d09c62c5c573862315962c1c08285c50606324c081404d827a0b1c26380130fd6002c03d84f717c22b2c20f81050cde322c0268363161a2c441ad80fa80f704f46eb8013001637141538199027a0b1c2638a75010e12dc21f821b14f9002e51281f30016200c3fe87a910ea210c331880a801701ec086800b089a112c1de89e704fa2cec223407b8d4a0cec1448a2503e6029c57384f700f60a9c044c1a501fa09dc6f1407b83e6289419d80a70d4a13dc57381cb03a60c9c3c980a10112354a005c33b0d9e002c4d984e71379002e086811309e2002c776886c80170cec08984f100160ef4224400b86761b3c27b81f316f6289400589cb00f618b464a8a130bd22cec64b8317174d002e19d800b063501ee19d86cf050210ea03cc62509dd01de309861901e22a0c00a856f167606ca015c5c317b9001e05280070056001c03b807900f6045c3b386eb01b90296003807705c2029443f81170ece0e8c05b88ad0fe90296052800700ee0b8408b87670dd6038a03ec5bd04d101de003807700fa0ecc00a800680fb189c00340778f721d9c789807d137e20540038767074601dc03d88ad056e070c3fc82c50432170c443407d8ece3c4c03e807b0d2a1f7a052c00700fa01ec4ef81168057045c3348654800f02e43dc800700561fa415480a50e9e1fca052c0070056029403c807b0cca1aec7d886b10fd900ae05282cb000e1fa401580b900f201dc03d8637013609940a6827701b61be417482cf0552374c07f82a0814b00ac3ca407585521e9a003c12300f201f4094800710c601d44c980a50d7610fc25e801310a9029609180070252218c26380b910460b2c03c8077014901d643180b910460b2c03c807d00ee11140cc8504800f1fa4339812900f201f403d80eb0ea61d441c683590266001c03a84c70c2212f405e82cb0d3e20742de8882817b02e440d8013103d01d605c807900f604b2003c1290fd219cc075875306b600ac05e80b9000e208405f883d1071001e09487e90ce603ac3a8835902663c4c3ac8753071a0b5409180b900ea01e403e84c70c2212f425d860701de07dc009800712e6038c063820d0fad03be40d884b059616f413340eb8fd219cc03e807b01d604cc2dc80ef000e1f5a099c07900fa21bc26386110972085c42340ef80fa01ec09940eb80fa01ec21f80eb01de04ce34a89be81df02e4413886f10fe0b2c263821b110d03ae398838d017201e403d80ef0fd201f403d85b901d504a6015807d00f604a4396830b0f461a543d2412980561e7c03c807d0c2212f43cd80130f39048e015807900fa048c3cf86850e5a0c2c3f4802b047a1e8432a87a2824702e403c807d02460b2c41086850e5a0c2c41387e9017201f403d86550b722094075c0eb0fad048e26680b900f201f403b812310421a14398835b0336058a091c4cd0fd201e403e807b0cca1aec21f8685047a219c40e886e81f7188c53d40e380f201ec40a86b1105503763588810818f031c3f4802b017a02e440c884d1045031e03e807b0d2a1d4c1c687e9005602f403c86b1129e213440040bf80f201dc16584d3014b06640b1402b8fd202e405282a9005601e403e80771a9e03746ea402b818e) (ReplayFast.packedGroup 6 0x70c30580070cf6021a020c9b30c4e006c08b87671e261cf400a800702fe26ba00dc9b30136006c00a801d077e26ba017c2d3032d006e4d9801b135e045c3b3873d002a00ae4538a26803726ac4a68041136600545d187671e2600bc5038b2303da0034015801b164101064d9801500c226bc4d9801517461d94572876d0d1a00bc4d48937032a010200dc2a70035018633b8515135d00be45689b2800f019c76a802f00ce001c154863704ee0074625806900ea15d466c8ed70f8a197c06a869a805f01e403085d500ce001c76a82a90c6e336430781c3005e02144c880390ce601ec58c848905462bea03dc1d7135901e600389aa80c3001c4d58079048200bc030809b0b8a188c4d48985135a1064318407997f6019a017c06900cd007603d89b0800f00740038a250001001e04d801d039e001c030802f0002249445485790b2a1a0457089cb16762c94312807d0b7a19fc3ac81eb015617fa017c02f0001019e00389b2805f001c017803d136500be033802f1321019e2de85c7156d00be00e802f000e018431282370e4e019c2ca848d15f9019e2e986ad0d52041418e84430769007600389b3000201842ca82b5007a00745a48583140a130403380790c4a264203cc99f04d21e1c03c8b1506d22c7a03cc4e91351019e2608adf15f62c8c5908a550c4a18bc272401d800200f415a801d00ce2b7c2468afa80cf000415a803d00ce257c2468a5e80cf01ec00082b500c2019c4f688ef154617243bf82ee80cf01ec00080611132171c15a899100f20e74177402f947e2a8c26988fc800f00bc0038061013624dc2e48a22805f00bc0038509112e022c000402f91ea00bc0308a22805f27bc003c007005e171408b876f073a292c0498cdb1231001e0308a23005e000404c88ad0c7e019c050842d000e20c419b809e800f001c4d640a18abe001c517891480cf0184511802f022e1d9c39e801500ce116c0e18a27113d019e0308a23097e026444b8001085a1754095863b04921264770833703ca186c1f48066805f000404c88ad0c7e0184434802f144612fc4c3876b085a0cdc124846300ce027c24c81e50c2e186c1f4409f8b320e3a017c8ad1226291408b876f073a00bc66d8a68813322b431081170ece1dbc1ce8099148a244c45c8b1305b2067c0178a688133026417081170ede0e7405280a10836027c4a740a5894a244204fc1170ede0e740cf894c8133000403080931446130412085370119024e2e2802f14d5022e04c887280c32264163894c8083005416280ce805f0adc0e78733056e073c0e382a718c63204045802f00c218542b5831500020454020811e80c30adc0e38c81011600bc2dd8061036e0a9c63182b7078623540324061856e071c0e78a471daa0adc0e182a7190216ec40385e9193a166408b8e5318ce1d9c06b80370e7a13dc0578e4f117e0182045c2b7039e3b540e382a718c632042dd80f9021a291c0db88d500ca035c4038015011600dc13c408b860e31942b28126810717d447840778c4618944e2899d00e3002c000406997ae0002030c5e30bba2cca02cc5a7012e1754216869d0bce21ac0ec405384ca2302013c4d9004e10b40954051898e09a2024c42307d5011e0d78118800f17742bd85210b8a045c0348a9b01d21a1c41a876d03560c143468fbd070a2e2c1f980e1000d00ee2c88046800f001c123402d800e0e82014c0071e09008e141859119f2008c20481e68047149c2c88b7d02fa0e5a00dc59100ae0232001c109023d000602c8a2100060004154802906e6027c01d801b004632bc0978ccc80470a044e3800d0cba1984076802319c5006e000809f06e600a400182a9001a006c14089c70cba198407685ad0047168400489d501f9006e001801b00020aa41b7802c8037000404f80290046000c15484d9003616842a0853d13ce014201dc001013e00a4011800305520d8401d80a70512012426c85a10a8214f4028cc4d07ce1e02024c00300020aa41b0803b005b027c1b9800d0b4204d435680a5005900ee04f8373001a0a0400d89c70b4204d42e9800901fa00b62d68ce48053000451088b08047000c154800100460a0405886a30941008e0008023143a0dca011c00305520004038809f086a006e55a85a08007000414583788003000c0068c2f005218ec00d852700460aa41478293116a00042a189f9084600240168a9708be285c06287eb00c2022c265402d803600a431d8003001a30bc01182930fe222d2011c5270c7601944fc828508461f1c22f8a1705060ff42a1878504ea020a00dc0290c7630bc001800d0036008c0168065050e014407c8b2f08be187c1d28552805b00b400d40018c3232b45b180008047008c016c2a90b41008e029863b185e01942118093031e008c41d80bf005d006e0148cd103c218ec617800303060cc41bb829316fa15c428d837f08123fa401d80bb005a126402486ff0035012630e8016805300a42cd8049055231fc3e2404980920a24014859b185e082c078800300ee0a5c211804900a61bfc05f834b09ba05dc029859b185e082c078800d018d01de14280498052166c1058c2f06ee000c014859b185e082c078800d052e0a042118b2f16e6044422f846106fe0f6c29d80e70cf210a4218804907a206fc11f80b2805330bc001800d005202d405b828f00ee))) (q (q (ReplayFast.packedGroup 6 0x229201fc005137900ee00287ea806f00144fd4033800a205a017c00512b100b6002898c805700144d34027800a250a012c00512d90056002899c8013273c002c4a5000a009400489b5115a026c5d5888b137100260008027013600240e581d3115a188408b87671e2600543dd892d128a151c2e482c512be09a4267895d07c62d244b4839b02a2259a00ac1170ede0e743b6868d002a000404d88ad005600b45a4808d0b221f4c01d89ef0bae1d0c1cb402d80662a044a9402b822e1d94572876d0d1a00544f285dd0cda24aa013c1170136001431389650eca2b944a882d10e7100960008005013600944da88ad0c4e24e42e480270056226c12082cd002a33ea015c025000a26d43448a6c804f00445364025800a0094456875f000a22b400987bc804b023400a800101360014012893b123a2e8c3b38769004e227438087bc804f001431082cd019a327c4c480111329009600481d3000215f4012813717d20a0457f40258c4e000453889ef01a5006e153890280330a9c631863b00c2042c30f400580320014009808c8033127c00d80191305006e0128019004e0014629801b022e1d9c39e8015005600c401482b71326070c0e38a270756147c4248037091d00ae03f895e804f045c3b486210182001a012c0190036045c3b3873d002a188422d81c3144e00944758268804b006422d8015022e1d9c39e81c3144e194c0154019804a00040088005002a045c3b3873d1e260cac01385bf0a46289c0e182890b6e0062013c49f133100960008005002218fc013802d005e02540128004805f001400080110c7e009c01680410baa220400281cd004b0094046402d80be01641538c53012e00b403380f6805b025c27081c70805009e0008011000a045c3b3873d002a17542998ae3004e070c5138774805728ec4808c1b15d900961ca81150139001601681170ece1cf400a802b005e1714012802d022e1d9c39e80150a6618fc15b8c6319020a9c0e18c8303aa214407983b1000a06a40dc80471c42166431d8043117a0b7401f86d1206601442eb8b53003d014608b876d0d1a07d41af8e1e807f045c3b3873d01e60772017c025005a045c3b3873d002a229c5138a10804b01b401681170eca2b942998001056e32040178cbf03aa0b3c16e82db004a0d9434c82a70cee2c6c1d387ae805f19dc15b82a705f2320c65f9097053900b602d805d0442045c3b6868d005a19b404d402d822e1dbc1ce876d0d1a016c036850100a20ee4000835d0442017401f80790136180413285e10bbe068420e802f0e361ec4016405d80b6045c3b38f1312d2026c363894480b700fc29986210002016c28081170ece19d44988011098201ca02dc051007e000400889330452016c003405180a2012c08b876f073a1db43468767044201744af824312b90176110809b00020d7402e89310cda180450a868f07ee037c20e824b02f21c6c3e0802c80bb090c49987971429012e0b7804a80a300fc000806f0022017466481170ece1884028800680bb000403780110a6601742e5808280bb188401f81170ed201bc000801100ba2252037c06f112201bc4468079111d01be08b876700de01d43be84d1129601e608b876f073a0b4450a809a80eb1c9408b8767007e14cc3108073941609a2037c1170ece257c268806f13a6306c4f4406f802a00fc037405d98b6001a02dc4c3144500fe01f849f13ad00fe31382210ca20ecc3b3873d044e1f82019c8ad127900a60198659007e08d40a280330cb200fc117902b0cae0814170815300ca052c02d823b02ea0bf47d486e704de00a201fc03300ce09c40198031012e051410e814f028a01cc0a4813f007e3fbc78381390242403201fc13f034606b400380f5076e108478d8147215a07f40c283ef033a028c0b981b306020174285803f048a05044a740678cb619644408c1f02d900ce01980d90cb6195c17e814502e100ce1538064806300c435e8b3d001a1dcc5f48407086600ca018c00d00ce00c2039cbbd05e1019e3b984db026e2cf40dd84f5085500c613882730ee6136c320822b02da2fa40188b3c8097044433d8bdf078a012a020c1c7012100460088537008201260348212808314dc020842d00ce01cc364808d09ee0122008c33709ba200c03a8011192901d65a4833709ba14dc23180d1192901ce0338041084e10bc6318113021a0adc15389e703aa320c0128033053a425c17b4067808210b4217833709ba175462682530ac6044c753807300ce0adc0e3846a80e72894034808480cf19e43c6830f027d010602085d5105a051419b83908087320415b82a700e62d9a020c043008214dc4074043866e21cc770844d00ce010c0a28ea716aa0f92033c2b5066e14dc1cc859304250186153864680932b9c044404197ea022a00ec61d006d006e2e28904800f006c0038ed512c1001e00d82a90002001c67e801c800f001c00d8bb302120aa40008cd90c6e047c011801d935626bc003801b0c6e14cc00e8cd9039a02b415c82a900920d3c4c8898505520c94034874f0bd2390424d8b28803b001c00d853305c218dc15c8cd917660aa408786d9015a010413b801d095e01cc52b878b09820b3c12e82c9126d012627085d5012e0124627805e808317342e28a06803726cc00d88ad135601044d789b3022e1d9c39e8015144e) (ReplayFast.packedGroup 5 0xac41ce8cda801f002c012400d9b06007c467400b8012003400580050026003c029807d0a420a9c108805b0022016403982b7038613ca007c2a7001200340058013001e113400a8c9d0b3217a40288e52802b0adc2968018801f0a9c0048211001a006c003808100660134023400980ee005404d800f001a0a9c013802300fa177431680170012016c010804504d21d143ac82cf0bfe098c17b4015801e003415380270af2005402b802a804f003c15380170f4e0026014802f0136008400b80090bb600b40138004805b003c0db82a7056e003400b80230bd2388c63480790261009e01382c50ea900a613c800f0cee136c0048be50056026c2ed802f0042005c0078045006e018402182c50c5e2e9c15381b71869008600784c100ca15f40064017802a0084016800f056e073c002832503860194022801700ea126c018803e8043021c003809b0012176c01d839b00521754007800d00aa01ac21680210df60edc0a28eac80ab00a4022802f0082005409e82c7007e139c35b403b813600a4039800f008a00ec00485db005e0b1c1308885061600140a8807e80770104014c5d5001e003404d803100522e0404b84e10076015402f800706562ffc1cd8009038a00fa02ac08105c900ee014806305ea1c34140803a80a709fc15b400f802a003c0208025008a1bc437a807b05960664175400f804a003c161802e801f003c04d802d00f6001c0428008801f00bc04d8009001e014c0628005193a02a2007c00900022d24002805d0baa025c2ed80a90c1e15e4065807b00aa31dc44086c1038610b4007869d063a0e6c39d405d8012014e02e8025004e176c0294065805a133c00a4045813616f4004403b8a7208d2015c48d0055005e07280088027004c00b82b50001005e03880138c7a004c22580170226022402282b7000a004c767844b0c7a005c089808900da112c009863d002e0004089810d008a02240088059001200ec0328b3f0ad62ef4128828280cb01f43118ecf00e6099c16a8027125200ba022c4af050201140324089815a12bc66c40178c7a004c225869b0d46196c00b40878c4a0052022c6130089007600e8856810b13140ab401d8c360072005c2b500150116022883280a7014c16886030c1a023a03fc5a300f901ce039807f01070044000407f8082134400a4005800a271203bc00500ed01c60028070809b0014026400b800a002a03ec005139501ee002874880f300143314075800a1ad2039c00511f101be002887880db00142fb4067800a15b2030c0050e510176002873680b7001418b4059800a27ca028c0051675011e00287a88087001456b4041800a)) (q (ReplayFast.packedGroup 3 0x54002800f0f8e004c01c865d0c1e0a8c1094015800a004c0008637002a005c67e86c2802f004c3d3401580d20012009c0050002004c15a80488023001404d800b002226d40018cd903862a6403489b680230014005800f12c6026c0008003047a0ad413b89391756130462486fc800700140348005059e18dc150829f000a000c00582130026080c08d811d19b2197c3d781b50e2e313c5d980c9009e13f400e4003800a000431b802319fa0ad41418bb3000628ca007ced50009002e5fd8004801313ac27389a0800b0024038800b000a002c02580088017020c0044005801e0104017800b00de019c002862300e6) (q (ReplayFast.packedGroup 1 0x2652003c005001e3364142804f015a042408280010c6e002c08f85b3178a008c2c9868b02fa157401a850d000e0e4c27b800912360032007c00500d2) (ReplayFast.packedGroup 0 0x1415480050002001c63f859319b2000c00880130136070c01e849b0d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31423 : (runProg 6 (evenMask 217) (s31423,get4 s31423 0) p31423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h80 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31423 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4379 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5283,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z6328 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2904 u64 64),(R Z7512 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1328 90),Z5663,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2238 u108 108),(R Z6632 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3321⟩,⟨⟨(R u65 Z428 65),(R Z5017 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨Z2454,(R Z6866 u99 99),Z2454,Z2454⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z5136 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1836 44),Z6032,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2671,(R Z7132 u28 28),Z2671,Z2671⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4439 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z5514 u93 93),Z1108,Z1108⟩,⟨Z2054,(R Z6412 u28 28),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7650 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z298,(R (R (R Z4917 u20 20) u84 84) u117 117),Z298,Z298⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5708,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u44 Z2259 44),Z6717,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3382⟩,⟨⟨(R u12 Z547 12),(R Z5038 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1724,(R (R Z5829 u109 109) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3692⟩,⟨⟨(R u12 Z775 12),(R (R Z5158 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1885,Z6108,Z1885,Z1885⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7238 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4543 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5552 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6476,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7747 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4969 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1471 u61 61),(R Z5740 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 Z2351 62),(R Z6757 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3469⟩,⟨⟨Z615,(R (R (R Z5070 u20 20) u84 84) u120 120),Z615,Z615⟩,⟨Z1755,Z5874,Z1755,Z1755⟩,⟨Z2599,Z6980,Z2599,Z2599⟩,Z3780⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1928,Z6188,Z1928,Z1928⟩,⟨(R u62 Z2780 62),(R Z7295 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4621 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,Z5618,Z1177,Z1177⟩,⟨Z2180,(R Z6548 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z7810,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4987 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,(R Z5766 u109 109),Z1606,Z1606⟩,⟨(R u126 Z2394 126),(R Z6811 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨Z675,(R (R (R Z5119 u20 20) u84 84) u109 109),Z675,Z675⟩,⟨(R u44 Z1820 44),Z5968,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2635,(R Z7038 u80 80),Z2635,Z2635⟩,Z3835⟩,⟨⟨(R Z943 u27 27),(R Z5233 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1969,Z6260,Z1969,Z1969⟩,⟨(R u63 Z2834 63),(R Z7439 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4391 u93 93) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1078,Z5296,Z1078,Z1078⟩,⟨(R u71 Z2013 71),(R Z6348 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7578 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R (R Z4712 u117 117) u120 120),Z267,Z267⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5677 u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u44 Z2243 44),(R Z6652 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3328⟩,⟨⟨(R u90 Z472 90),Z5022,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1672 1),(R Z5803 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u44 Z2461 44),Z6883,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R (R Z5142 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1857,Z6048,Z1857,Z1857⟩,⟨Z2678,(R Z7178 u28 28),Z2678,Z2678⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4458 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R Z5519 u93 93),Z1115,Z1115⟩,⟨Z2058,Z6428,Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4924,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5714 u120 120),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2297,Z6725,Z2297,Z2297⟩,Z3388⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z5048 u120 120),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1735,(R Z5844 u120 120),Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6937 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z811,(R (R (R Z5165 u20 20) u84 84) u109 109),Z811,Z811⟩,⟨Z1895,Z6124,Z1895,Z1895⟩,⟨Z2731,Z7247,Z2731,Z2731⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4576 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R Z6493 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7754 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4973 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1515 62),(R Z5750 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),(R Z6779 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨Z623,(R (R (R Z5104 u20 20) u84 84) u93 93),Z623,Z623⟩,⟨Z1760,Z5898,Z1760,Z1760⟩,⟨(R Z2608 u122 122),Z6990,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3801⟩,⟨⟨Z897,(R (R (R Z5184 u20 20) u84 84) u120 120),Z897,Z897⟩,⟨Z1937,Z6204,Z1937,Z1937⟩,⟨(R u62 Z2787 62),(R Z7322 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4628 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R Z5626 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2187 u122 122),(R Z6568 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3230 63),(R Z7832 u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4994 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5779 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R Z6840 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3589⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1824,Z5984,Z1824,Z1824⟩,⟨Z2652,Z7048,Z2652,Z2652⟩,Z3860⟩,⟨⟨(R Z966 u84 84),(R Z5244 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z6276,Z1974,Z1974⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7450 u28 28) u80 80),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4407 u93 93) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1087,(R (R Z5307 u117 117) u120 120),Z1087,Z1087⟩,⟨(R Z2024 u99 99),Z6368,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7592 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z271,(R (R Z4908 u20 20) u84 84),Z271,Z271⟩,⟨(R u91 Z1374 91),Z5691,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6680,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3351⟩,⟨⟨(R u90 Z485 90),(R Z5029 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1692 65),(R Z5814 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6905,Z2488,Z2488⟩,Z3663⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6064 u28 28),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2695,(R Z7193 u80 80),Z2695,Z2695⟩,Z3907⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4484 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R Z5530 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2071,Z6448,Z2071,Z2071⟩,⟨(R u57 Z3032 57),Z7722,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4929 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1449,(R Z5721 u117 117),Z1449,Z1449⟩,⟨Z2310,(R Z6741 u99 99),Z2310,Z2310⟩,Z3430⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z5062 u20 20) u84 84),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6959,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1920 u117 117),(R Z6144 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2740 u61 61),(R Z7258 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R (R Z4133 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4590 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z6508 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3192 62),(R Z7767 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4977 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1557 63),Z5756,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2367 62),(R Z6788 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3506⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1764,(R Z5926 u99 99),Z1764,Z1764⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,Z3808⟩,⟨⟨Z909,(R (R (R Z5190 u20 20) u84 84) u120 120),Z909,Z909⟩,⟨Z1953,Z6224,Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z7340,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4636 u109 109) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1210,(R Z5634 u117 117),Z1210,Z1210⟩,⟨(R u44 Z2196 44),Z6584,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1637,(R Z5786 u120 120),Z1637,Z1637⟩,⟨Z2423,(R Z6846 u28 28),Z2423,Z2423⟩,Z3610⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5128 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1828,Z6000,Z1828,Z1828⟩,⟨(R Z2662 u99 99),Z7059,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3866⟩,⟨⟨Z1038,(R Z5265 u120 120),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z6296 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7458 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R Z5510 u93 93),Z1101,Z1101⟩,⟨Z2044,Z6392,Z2044,Z2044⟩,⟨(R u121 Z2958 121),Z7632,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R (R (R Z4913 u20 20) u84 84) u109 109),Z294,Z294⟩,⟨(R u91 Z1384 91),(R Z5699 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2254 44),Z6708,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3373⟩,⟨⟨(R Z519 u27 27),(R (R Z5033 u109 109) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1704 65),(R (R Z5820 u109 109) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u80 80),Z6911,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3677⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1870 u108 108),Z6084,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7199 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4069⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4523 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5542 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u120 120),Z6460,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3058 121),(R (R Z7741 u28 28) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4935,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1459,(R (R Z5729 u109 109) u120 120),Z1459,Z1459⟩,⟨(R Z2319 u61 61),Z6750,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3449⟩,⟨⟨Z605,(R (R Z5066 u20 20) u84 84),Z605,Z605⟩,⟨Z1750,(R (R Z5863 u117 117) u120 120),Z1750,Z1750⟩,⟨Z2585,Z6973,Z2585,Z2585⟩,Z3763⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6168,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z7264,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4608 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5608,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2147 44),Z6528,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3197 126),Z7796,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4982,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u27 27),(R Z5761 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2388 126),(R Z6799 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨Z654,(R (R (R Z5113 u20 20) u84 84) u93 93),Z654,Z654⟩,⟨Z1790,Z5950,Z1790,Z1790⟩,⟨Z2630,(R Z7016 u99 99),Z2630,Z2630⟩,Z3827⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5226 u93 93),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1961,Z6244,Z1961,Z1961⟩,⟨Z2826,(R Z7360 u28 28),Z2826,Z2826⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5644 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2207,(R Z6604 u99 99),Z2207,Z2207⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u65 Z415 65),Z5010,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1654 u94 94),(R (R Z5792 u109 109) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2449 u109 109),Z6858,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3617⟩,⟨⟨(R u7 Z713 7),(R (R Z5132 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1832 44),Z6012,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2666,(R Z7077 u80 80),Z2666,Z2666⟩,Z3875⟩,⟨⟨Z1049,(R Z5274 u120 120),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z6312 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R Z7482 u80 80),Z2888,Z2888⟩,(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4380 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5285 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z6332 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2933 57),Z7520,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4683 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5670,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6636 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3322⟩,⟨⟨(R u65 Z431 65),(R Z5018 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z5798 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2455 44),(R Z6867 u99 99),(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R (R Z5138 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨Z2672,(R Z7134 u28 28),Z2672,Z2672⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,(R Z5515 u93 93),Z1109,Z1109⟩,⟨Z2055,Z6416,Z2055,Z2055⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7651 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5709 u109 109),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6719,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3384⟩,⟨⟨(R u12 Z548 12),(R Z5039 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1726,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z6929,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨(R u12 Z776 12),(R (R Z5159 u20 20) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1888,(R Z6112 u80 80),Z1888,Z1888⟩,⟨Z2722,Z7239,Z2722,Z2722⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4548,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5559 u93 93) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3102,(R (R Z7749 u28 28) u99 99),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z329 71),(R Z4970 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1504 62),Z5741,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2354 62),Z6759,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨Z618,(R (R Z5071 u20 20) u84 84),Z618,Z618⟩,⟨Z1757,Z5878,Z1757,Z1757⟩,⟨Z2602,Z6981,Z2602,Z2602⟩,Z3782⟩,⟨⟨Z864,(R (R (R Z5180 u20 20) u84 84) u120 120),Z864,Z864⟩,⟨Z1929,Z6192,Z1929,Z1929⟩,⟨(R u62 Z2781 62),(R Z7298 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4623 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5621 u117 117),Z1182,Z1182⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6552 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7822 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4988 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1608,Z5769,Z1608,Z1608⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,Z3546⟩,⟨⟨Z676,(R (R Z5120 u20 20) u84 84),Z676,Z676⟩,⟨Z1821,(R Z5972 u80 80),Z1821,Z1821⟩,⟨Z2640,Z7042,Z2640,Z2640⟩,Z3854⟩,⟨⟨(R u91 Z954 91),Z5237,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1971,Z6264,Z1971,Z1971⟩,⟨(R u63 Z2836 63),(R Z7441 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4392 u93 93) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6352,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R Z4716 u117 117),Z268,Z268⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5678,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2245 44),Z6656,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3333⟩,⟨⟨Z473,Z5023,Z473,Z473⟩,⟨(R u1 Z1674 1),(R Z5804 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3647⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1860,Z6052,Z1860,Z1860⟩,⟨Z2680,Z7179,Z2680,Z2680⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4459 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5524 u93 93) u109 109),Z1118,Z1118⟩,⟨Z2061,Z6432,Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4925,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1427 91),(R Z5717 u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2299,Z6731,Z2299,Z2299⟩,Z3390⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1739,(R (R Z5847 u117 117) u120 120),Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z6940 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z6132 u28 28),Z1897,Z1897⟩,⟨Z2732,(R Z7252 u28 28),Z2732,Z2732⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4579 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),(R Z6496 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7757 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4974 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1516 62),(R Z5753 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2362 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨Z625,(R (R (R Z5105 u20 20) u84 84) u93 93),Z625,Z625⟩,⟨Z1761,Z5902,Z1761,Z1761⟩,⟨(R Z2610 u122 122),Z6991,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3803⟩,⟨⟨(R u90 Z899 90),(R (R Z5185 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1948,(R Z6208 u99 99),Z1948,Z1948⟩,⟨(R u62 Z2789 62),(R Z7333 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4632 u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1205 u20 20),(R (R Z5629 u109 109) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6572,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3231 63),Z7842,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z367 71),Z5002,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5780 u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2413 63),(R (R Z6841 u28 28) u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3591⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5124 u20 20) u84 84) u120 120),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨Z2657,Z7050,Z2657,Z2657⟩,Z3861⟩,⟨⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7451 u28 28) u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4408 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z5308 u117 117),Z1088,Z1088⟩,⟨Z2030,(R Z6376 u99 99),Z2030,Z2030⟩,⟨(R u121 Z2954 121),(R Z7594 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,(R (R Z4909 u20 20) u84 84),Z289,Z289⟩,⟨(R u91 Z1375 91),Z5693,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 Z2250 44),Z6684,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3352⟩,⟨⟨(R u90 Z486 90),(R Z5030 u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1694 65),(R Z5817 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),Z6906,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3670⟩,⟨⟨(R u71 Z751 71),(R (R Z5150 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1867 u99 99),Z6068,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2700,(R (R Z7195 u80 80) u99 99),Z2700,Z2700⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),(R (R Z5534 u93 93) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2074,Z6452,Z2074,Z2074⟩,⟨(R u121 Z3046 121),Z7726,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4932,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1450,(R Z5725 u109 109),Z1450,Z1450⟩,⟨Z2313,Z6746,Z2313,Z2313⟩,Z3441⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R (R Z5063 u20 20) u84 84),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1744,(R (R Z5857 u117 117) u120 120),Z1744,Z1744⟩,⟨Z2560,(R Z6961 u28 28),Z2560,Z2560⟩,Z3742⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6148,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2741 u61 61),Z7259,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4591 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5596,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3193 62),(R Z7768 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4979,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1563 63),(R Z5757 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2368 62),(R Z6791 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1779,Z5930,Z1779,Z1779⟩,⟨Z2619,(R Z6998 u28 28),Z2619,Z2619⟩,Z3809⟩,⟨⟨(R u90 Z910 90),(R Z5222 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1954,Z6232,Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R Z7343 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4640 u109 109) u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1222,Z5636,Z1222,Z1222⟩,⟨(R u44 Z2198 44),Z6592,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z398 1),Z5007,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1639,(R Z5789 u109 109),Z1639,Z1639⟩,⟨Z2432,Z6855,Z2432,Z2432⟩,Z3613⟩,⟨⟨Z705,(R (R Z5129 u20 20) u84 84),Z705,Z705⟩,⟨(R u44 Z1829 44),(R Z6001 u99 99),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2663 u99 99),(R Z7070 u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3868⟩,⟨⟨Z1044,Z5266,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z6300 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2882,(R (R Z7461 u80 80) u99 99),Z2882,Z2882⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4431,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5511 u93 93),Z1103,Z1103⟩,⟨Z2048,Z6400,Z2048,Z2048⟩,⟨(R u121 Z2959 121),(R Z7633 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,(R (R Z4914 u20 20) u84 84),Z295,Z295⟩,⟨(R u91 Z1387 91),Z5700,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6712,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3375⟩,⟨⟨(R u91 Z535 91),(R Z5034 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1706 u99 99),(R Z5821 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6920,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3689⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7200 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4524 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),Z6464,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7742 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4966 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,(R Z5730 u109 109),Z1461,Z1461⟩,⟨(R Z2320 u61 61),Z6753,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3451⟩,⟨⟨Z606,(R (R Z5067 u20 20) u84 84),Z606,Z606⟩,⟨Z1752,(R Z5864 u117 117),Z1752,Z1752⟩,⟨Z2586,(R Z6975 u99 99),Z2586,Z2586⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6172,Z1925,Z1925⟩,⟨Z2772,(R Z7265 u99 99),Z2772,Z2772⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4610 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5610,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2151 44),Z6532,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3198 126),(R Z7798 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4983 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1584 91),(R Z5762 u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2390 126),Z6806,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨Z656,(R (R Z5115 u20 20) u84 84),Z656,Z656⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨Z2632,Z7024,Z2632,Z2632⟩,Z3829⟩,⟨⟨(R Z940 u20 20),(R (R Z5227 u93 93) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1962,Z6248,Z1962,Z1962⟩,⟨(R u63 Z2827 63),(R (R Z7413 u28 28) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4663 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1232 u120 120),(R (R Z5647 u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2228,Z6612,Z2228,Z2228⟩,Z3317⟩,⟨⟨(R u65 Z418 65),Z5012,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5793 u109 109) u120 120),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6860,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R (R Z5133 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1833 44),Z6020,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2667,(R Z7080 u80 80),Z2667,Z2667⟩,Z3876⟩,⟨⟨Z1050,Z5275,Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z6316 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,(R Z7488 u80 80),Z2897,Z2897⟩,(R Z4244 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4387 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R (R Z5288 u109 109) u117 117),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z6340 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),Z7566,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4684 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5673,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6644 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3325⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z5799 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2456,Z6875,Z2456,Z2456⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1838 44),Z6040,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,(R Z7173 u80 80),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4447,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R (R Z5517 u93 93) u117 117),Z1112,Z1112⟩,⟨Z2056,Z6420,Z2056,Z2056⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7659,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4919 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5710,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6723,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3385⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5040,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1729,(R (R Z5833 u109 109) u117 117),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6931,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1893,Z6116,Z1893,Z1893⟩,⟨Z2723,Z7242,Z2723,Z2723⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R (R Z5560 u93 93) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6488,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7752 u28 28) u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4971 u93 93) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1509 62),(R (R Z5747 u117 117) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),Z6761,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3488⟩,⟨⟨Z620,(R (R (R Z5102 u20 20) u84 84) u93 93),Z620,Z620⟩,⟨Z1758,Z5886,Z1758,Z1758⟩,⟨Z2605,(R Z6982 u28 28),Z2605,Z2605⟩,Z3784⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5181 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1931,(R Z6196 u28 28),Z1931,Z1931⟩,⟨(R u62 Z2783 62),(R Z7304 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4624 u109 109),Z141,Z141⟩,⟨Z1197,Z5623,Z1197,Z1197⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6560 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3228 63),(R Z7824 u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4989,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,(R Z5771 u120 120),Z1614,Z1614⟩,⟨Z2402,(R Z6832 u99 99),Z2402,Z2402⟩,Z3548⟩,⟨⟨Z677,(R (R Z5121 u20 20) u84 84),Z677,Z677⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨Z2643,Z7044,Z2643,Z2643⟩,Z3858⟩,⟨⟨(R u91 Z958 91),(R Z5239 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,(R Z6268 u99 99),Z1972,Z1972⟩,⟨(R u63 Z2839 63),(R Z7442 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4393 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1081,(R Z5300 u120 120),Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R (R Z7590 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4904 u20 20) u84 84),Z269,Z269⟩,⟨(R u91 Z1372 91),(R Z5685 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6664,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3335⟩,⟨⟨(R u90 Z476 90),(R Z5025 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1677 1),Z5805,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u44 Z2472 44),Z6889,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3649⟩,⟨⟨(R u71 Z746 71),(R (R Z5146 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1863,Z6056,Z1863,Z1863⟩,⟨Z2683,(R Z7191 u80 80),Z2683,Z2683⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),(R Z5527 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2067,Z6440,Z2067,Z2067⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7702,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4926,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1433 90),Z5718,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2304,(R Z6733 u80 80),Z2304,Z2304⟩,Z3425⟩,⟨⟨(R u12 Z557 12),(R (R Z5060 u20 20) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1740,(R Z5850 u120 120),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6944 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6136,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2735,(R Z7254 u28 28),Z2735,Z2735⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4580 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R Z5577 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z6500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7761 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z334,(R (R Z4975 u93 93) u117 117),Z334,Z334⟩,⟨(R u62 Z1520 62),Z5754,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),(R Z6785 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1762,Z5906,Z1762,Z1762⟩,⟨(R Z2611 u122 122),(R Z6993 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3805⟩,⟨⟨(R u90 Z907 90),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1949,Z6212,Z1949,Z1949⟩,⟨(R u62 Z2790 62),Z7337,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4633 u109 109) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1206,(R Z5630 u109 109),Z1206,Z1206⟩,⟨Z2189,(R Z6576 u99 99),Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7848,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z5003,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5783 u117 117) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),(R Z6843 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3594⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5125 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u44 Z1826 44),(R Z5992 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2660 u99 99),Z7051,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3862⟩,⟨⟨Z1032,(R Z5260 u109 109),Z1032,Z1032⟩,⟨Z1976,Z6288,Z1976,Z1976⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7452 u28 28) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4411 u93 93) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z5310 u120 120),Z1098,Z1098⟩,⟨Z2036,Z6380,Z2036,Z2036⟩,⟨(R u121 Z2955 121),(R Z7596 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R (R Z4910 u20 20) u84 84),Z292,Z292⟩,⟨(R u91 Z1376 91),(R Z5695 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6688,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3353⟩,⟨⟨(R Z488 u76 76),(R Z5031 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5818 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6907 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3671⟩,⟨⟨(R Z754 u80 80),(R (R Z5151 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z6076 u99 99),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2706,(R Z7196 u80 80),Z2706,Z2706⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R Z5537 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u120 120),(R Z6453 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3047 121),Z7732,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4933 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1455,(R Z5727 u109 109),Z1455,Z1455⟩,⟨(R Z2316 u61 61),Z6748,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3443⟩,⟨⟨Z599,(R (R Z5064 u20 20) u84 84),Z599,Z599⟩,⟨Z1746,(R Z5858 u117 117),Z1746,Z1746⟩,⟨Z2581,Z6965,Z2581,Z2581⟩,Z3754⟩,⟨⟨(R u65 Z840 65),(R (R Z5172 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6152,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2743 u61 61),Z7262,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z88,Z4595,Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5600 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u109 109),Z6516,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7781 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4980,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1568 63),(R Z5758 u120 120),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2370,Z6794,Z2370,Z2370⟩,Z3519⟩,⟨⟨Z652,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z652,Z652⟩,⟨Z1787,Z5934,Z1787,Z1787⟩,⟨Z2620,(R Z6999 u28 28),Z2620,Z2620⟩,Z3823⟩,⟨⟨(R Z913 u84 84),(R Z5223 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,(R Z6236 u80 80),Z1956,Z1956⟩,⟨(R u126 Z2818 126),(R Z7356 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4644 u109 109),Z194,Z194⟩,⟨(R Z1229 u84 84),Z5641,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,Z6596,Z2200,Z2200⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z404 1),(R Z5008 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1650,(R Z5790 u109 109),Z1650,Z1650⟩,⟨Z2434,(R Z6856 u99 99),Z2434,Z2434⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R Z6004 u99 99),Z1830,Z1830⟩,⟨(R Z2664 u99 99),(R Z7073 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3873⟩,⟨⟨Z1046,(R Z5269 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z6304 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,(R (R Z7472 u80 80) u99 99),Z2884,Z2884⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z5512 u93 93),Z1105,Z1105⟩,⟨Z2052,Z6404,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7641,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,(R (R Z4915 u20 20) u84 84),Z296,Z296⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5703 u117 117),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6714,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3376⟩,⟨⟨(R u91 Z538 91),Z5036,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1712,(R Z5826 u109 109),Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6922 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3690⟩,⟨⟨Z773,(R (R Z5155 u20 20) u84 84),Z773,Z773⟩,⟨Z1876,Z6100,Z1876,Z1876⟩,⟨(R Z2716 u84 84),(R Z7201 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4087⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5549 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),(R Z6468 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7743 u28 28),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4967 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,(R Z5734 u117 117),Z1464,Z1464⟩,⟨(R Z2321 u61 61),(R Z6754 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3456⟩,⟨⟨Z609,(R (R Z5068 u20 20) u84 84),Z609,Z609⟩,⟨Z1753,(R Z5866 u120 120),Z1753,Z1753⟩,⟨Z2590,Z6976,Z2590,Z2590⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R (R Z5176 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,(R Z6176 u80 80),Z1926,Z1926⟩,⟨(R u62 Z2774 62),(R Z7273 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4611 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,(R Z6536 u28 28),Z2161,Z2161⟩,⟨(R u126 Z3201 126),(R Z7800 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4984,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1585 91),(R (R Z5764 u109 109) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2391 126),(R Z6808 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨Z657,(R (R Z5116 u20 20) u84 84),Z657,Z657⟩,⟨Z1818,Z5960,Z1818,Z1818⟩,⟨Z2633,Z7026,Z2633,Z2633⟩,Z3830⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z5230 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1963,Z6252,Z1963,Z1963⟩,⟨(R u63 Z2830 63),(R Z7421 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4664 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5650 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6620,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R Z5013 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5794 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6861,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,Z6024,Z1834,Z1834⟩,⟨Z2668,(R Z7097 u28 28),Z2668,Z2668⟩,Z3877⟩,⟨⟨(R Z1072 u117 117),Z5278,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),(R Z6320 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2899 u64 64),(R Z7491 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4390 u93 93) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,(R (R Z5289 u109 109) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z6344 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),(R Z7568 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z247,(R (R Z4711 u117 117) u120 120),Z247,Z247⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5674,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R Z2241 u99 99),(R Z6648 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3326⟩,⟨⟨(R u12 Z453 12),(R Z5021 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1668 1),Z5800,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u44 Z2459 44),Z6876,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3644⟩,⟨⟨(R u7 Z725 7),(R (R Z5141 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,(R Z6044 u80 80),Z1856,Z1856⟩,⟨Z2677,Z7177,Z2677,Z2677⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5518 u93 93) u120 120),Z1114,Z1114⟩,⟨Z2057,(R Z6424 u99 99),Z2057,Z2057⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4923 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u91 (R u90 Z1421 90) 91),(R Z5713 u117 117),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z6724 u99 99),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3386⟩,⟨⟨(R u12 Z551 12),(R Z5047 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1734,(R (R Z5835 u109 109) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2535 121),(R Z6934 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨Z782,(R (R Z5163 u20 20) u84 84),Z782,Z782⟩,⟨Z1894,Z6120,Z1894,Z1894⟩,⟨Z2729,Z7245,Z2729,Z2729⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4575 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u122 122),(R (R Z7753 u28 28) u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4972 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1510 62),(R Z5748 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),Z6762,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3489⟩,⟨⟨Z621,(R (R (R Z5103 u20 20) u84 84) u93 93),Z621,Z621⟩,⟨Z1759,(R Z5894 u80 80),Z1759,Z1759⟩,⟨(R Z2607 u122 122),Z6986,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3789⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1936,Z6200,Z1936,Z1936⟩,⟨(R u62 Z2786 62),(R Z7305 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4627 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1202,(R Z5625 u109 109),Z1202,Z1202⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6564 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3229 63),(R Z7825 u99 99),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4993,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1620,Z5772,Z1620,Z1620⟩,⟨(R u63 Z2404 63),Z6836,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3550⟩,⟨⟨Z683,(R (R Z5122 u20 20) u84 84),Z683,Z683⟩,⟨(R u44 Z1823 44),Z5980,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2646,(R Z7046 u99 99),Z2646,Z2646⟩,Z3859⟩,⟨⟨(R u91 Z961 91),(R Z5243 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1973,Z6272,Z1973,Z1973⟩,⟨(R u63 Z2840 63),(R Z7443 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4405 u93 93) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6360,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R (R Z4907 u20 20) u84 84) u93 93),Z270,Z270⟩,⟨(R u91 Z1373 91),Z5687,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2248 44),Z6672,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3341⟩,⟨⟨(R u90 Z483 90),(R Z5026 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1678 1),(R (R Z5811 u117 117) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2482,Z6892,Z2482,Z2482⟩,Z3651⟩,⟨⟨(R u71 Z748 71),(R (R Z5148 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6060,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2694,(R (R Z7192 u28 28) u80 80),Z2694,Z2694⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4480,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),(R (R Z5529 u93 93) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2069,Z6444,Z2069,Z2069⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7705 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4927,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1448,Z5719,Z1448,Z1448⟩,⟨Z2306,Z6740,Z2306,Z2306⟩,Z3427⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R (R Z5061 u20 20) u84 84),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1741,(R Z5854 u120 120),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6957,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u109 109),Z6140,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2738,(R Z7255 u28 28),Z2738,Z2738⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4589 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R (R Z5578 u93 93) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z6504,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R Z7766 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4976 u93 93) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R (R Z6786 u80 80) u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1763,Z5918,Z1763,Z1763⟩,⟨(R Z2612 u122 122),(R Z6995 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3806⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z7338,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4635 u109 109) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1207 u20 20),Z5632,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2194 44),Z6580,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z387,(R Z5004 u109 109),Z387,Z387⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5784 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2417 63),(R Z6845 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3596⟩,⟨⟨(R Z703 u94 94),(R (R Z5127 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u44 Z1827 44),Z5996,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2661,Z7056,Z2661,Z2661⟩,Z3864⟩,⟨⟨Z1034,(R Z5264 u117 117),Z1034,Z1034⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7456 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4416 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R Z5509 u93 93),Z1100,Z1100⟩,⟨Z2042,Z6384,Z2042,Z2042⟩,⟨(R u121 Z2956 121),(R Z7613 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R (R Z4911 u20 20) u84 84),Z293,Z293⟩,⟨(R u91 Z1377 91),Z5696,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6705,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3372⟩,⟨⟨Z493,(R (R Z5032 u109 109) u117 117),Z493,Z493⟩,⟨(R u65 Z1703 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6908,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3675⟩,⟨⟨(R u12 Z764 12),(R (R Z5152 u20 20) u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6080,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2713 u120 120),(R Z7197 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4504 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5538 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2078,(R Z6456 u28 28),Z2078,Z2078⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7739 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4934 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,(R (R Z5728 u109 109) u117 117),Z1458,Z1458⟩,⟨(R Z2318 u61 61),(R Z6749 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3446⟩,⟨⟨Z603,(R (R (R Z5065 u20 20) u84 84) u109 109),Z603,Z603⟩,⟨Z1749,(R Z5860 u120 120),Z1749,Z1749⟩,⟨Z2582,(R Z6972 u28 28),Z2582,Z2582⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R (R Z5173 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6160,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2744 u61 61),Z7263,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z4138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5601,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z7788,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4981,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u63 Z1569 63),Z5759,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2386 126),Z6798,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨Z653,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z653,Z653⟩,⟨Z1788,Z5942,Z1788,Z1788⟩,⟨Z2623,Z7003,Z2623,Z2623⟩,Z3826⟩,⟨⟨Z917,(R Z5225 u93 93),Z917,Z917⟩,⟨Z1957,Z6240,Z1957,Z1957⟩,⟨Z2825,(R Z7359 u28 28),Z2825,Z2825⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5643 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2206,Z6600,Z2206,Z2206⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z405 1),(R Z5009 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5791 u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6857,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3616⟩,⟨⟨(R u7 Z710 7),(R (R Z5131 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨(R Z2665 u99 99),(R (R Z7075 u80 80) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3874⟩,⟨⟨Z1047,(R Z5273 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R Z6308 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,(R Z7481 u80 80),Z2885,Z2885⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4435,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z5513 u93 93) u109 109),Z1106,Z1106⟩,⟨Z2053,Z6408,Z2053,Z2053⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z7645 u28 28) u99 99),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z297,(R (R Z4916 u20 20) u84 84),Z297,Z297⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5705 u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6716 u80 80),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3380⟩,⟨⟨(R Z541 u76 76),Z5037,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1723,(R (R Z5828 u109 109) u117 117),Z1723,Z1723⟩,⟨Z2507,Z6923,Z2507,Z2507⟩,Z3691⟩,⟨⟨Z774,(R (R (R Z5157 u20 20) u84 84) u109 109),Z774,Z774⟩,⟨Z1879,Z6104,Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7217 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u120 120),Z6472,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,(R Z7746 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z4968 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u61 61),(R Z5739 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2348,Z6756,Z2348,Z2348⟩,Z3458⟩,⟨⟨Z612,(R (R (R Z5069 u20 20) u84 84) u117 117),Z612,Z612⟩,⟨Z1754,(R (R Z5869 u117 117) u120 120),Z1754,Z1754⟩,⟨Z2596,Z6979,Z2596,Z2596⟩,Z3778⟩,⟨⟨(R u65 Z856 65),(R (R Z5178 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1927,Z6184,Z1927,Z1927⟩,⟨(R u62 Z2777 62),(R Z7275 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5617 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z6544 u28 28) u99 99),Z2171,Z2171⟩,⟨(R u126 Z3202 126),(R Z7801 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4985,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5765 u109 109) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z6810,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3531⟩,⟨⟨Z663,(R (R Z5117 u20 20) u84 84),Z663,Z663⟩,⟨Z1819,Z5964,Z1819,Z1819⟩,⟨Z2634,Z7037,Z2634,Z2634⟩,Z3833⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5231 u93 93) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1966,(R Z6256 u28 28),Z1966,Z1966⟩,⟨(R u63 Z2833 63),(R Z7428 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5661,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6628,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3319⟩,⟨⟨(R u65 Z424 65),Z5015,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5796,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6864 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1835 44),Z6028,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,Z7112,Z2669,Z2669⟩,Z3878⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5281 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z6324 u80 80) u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2900 u64 64),Z7510,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4369 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31423 ok31423)
