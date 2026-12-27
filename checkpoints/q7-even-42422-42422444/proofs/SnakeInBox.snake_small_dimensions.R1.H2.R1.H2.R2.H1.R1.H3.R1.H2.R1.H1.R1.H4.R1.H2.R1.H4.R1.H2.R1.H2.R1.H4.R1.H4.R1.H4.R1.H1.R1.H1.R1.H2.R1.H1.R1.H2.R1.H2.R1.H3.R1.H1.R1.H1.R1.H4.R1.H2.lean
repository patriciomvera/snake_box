import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274916986924) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 8412634117704157593628) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448523) (lf 1117002666804461640) (lf 14027448523) (lf 14027448523)) (node (lf 974951) (lf 127557308121096) (lf 974951) (lf 974951))) (node (node (lf 7527046280383705464964) (lf 112159515033676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 918828888023990316) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023575) (lf 123152819372128) (lf 2023575) (lf 2023575)) (node (lf 3326223) (lf 6272568606372032331796) (lf 3326223) (lf 3326223))) (node (node (lf 14295408773) (lf 1008900880973791256) (lf 14295408773) (lf 14295408773)) (node (lf 483375) (lf 918834386655871030) (lf 483375) (lf 483375)) (node (lf 141302345490593) (lf 1130494776270176282) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162443) (lf 101165405241370) (lf 3162443) (lf 3162443))) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 126457663258818) (lf 123152819290170) (lf 126457663258818) (lf 126457663258818)) (node (lf 13355938164705535279146) (lf 1130534363252768862) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3375485) (lf 7674755369545411149892) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1204363) (lf 105562444922938) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1116978477548650524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 1026932871938129996) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956185273) (lf 8191020978444014092300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433759) (lf 9329000538) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 94565114265644) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133398212635) (lf 137998775795720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195163) (lf 720657310145576980) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 105557411708952) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027619828400288) (lf 8486511180285328752694) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 137999447425056) (lf 15369789635) (lf 15369789635)) (node (lf 3277145) (lf 127554086961184) (lf 3277145) (lf 3277145))) (node (node (lf 53330676293661) (lf 7527046286976412385308) (lf 53330676293661) (lf 53330676293661)) (node (lf 99739700883462732043010058) (lf 900825486107148352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 81369766199304) (lf 15906480301) (lf 15906480301)) (lf 3892510727))) (node (node (node (lf 13221601413) (lf 136347495383047) (lf 13221601413) (lf 13221601413)) (node (lf 11879686315) (lf 819749696221659180) (lf 11879686315) (lf 11879686315)) (node (lf 941365585509941392) (lf 116555749474388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754267504860) (lf 6272613637970259607564) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11879456909) (lf 1117018059967332363) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 900819985864540214) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1130488178260787212) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 5903651740395191353366) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 1026926274868150296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 105559156588602) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1130517867088445482) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 127554489614374) (lf 3424613) (lf 3424613))) (node (node (lf 8265006124671624773776) (lf 8412535038512355262492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 51132458639373) (lf 1008911876090445888) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040706222) (lf 792721498568917000) (lf 16040706222) (lf 16040706222)) (lf 819740903416971292))) (node (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 1116987273641410604) (lf 385067) (lf 385067)) (node (lf 48933972254741) (lf 123152416637018) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8781415867995595816972) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 900805692213133336) (lf 12013723795) (lf 12013723795)) (node (lf 3959775259) (lf 8486367065097252634678) (lf 3959775259) (lf 3959775259)) (node (lf 15101321423) (lf 138001058529300) (lf 15101321423) (lf 15101321423)) (node (lf 3178813) (lf 6125039693076896153626) (lf 3178813) (lf 3178813))) (node (node (lf 85837127663781805736230924) (lf 1008918473160097816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377247941) (lf 112157300195386) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 16846225592) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441009) (lf 7674728336952530599984) (lf 3441009) (lf 3441009))) (node (node (lf 1417379) (lf 7822284264148849655836) (lf 1417379) (lf 1417379)) (node (lf 130306155323533) (lf 1035933474928508992) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 96762929217544) (lf 2023651) (lf 2023651)) (lf 85771236016156)))) (node (node (node (node (lf 155655) (lf 918834388870463542) (lf 155655) (lf 155655)) (node (lf 3288653833) (lf 9150503880653881835548) (lf 3288653833) (lf 3288653833)) (node (lf 1695947) (lf 1035937872572366920) (lf 1695947) (lf 1695947)) (node (lf 2040055) (lf 130857453862920) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 1008922871206674443) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 918828889097732140) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 125351842627684) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 675621313871790100) (lf 3277077) (lf 3277077))) (node (node (lf 10256524826167014998022) (lf 1116987273641295896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 8412670160794827784246) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 1130514567479771162) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375437) (lf 909811793030365210) (lf 3375437) (lf 3375437))) (node (node (lf 6375596055) (lf 125351439925272) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 1117018059967332410) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194667) (lf 720652908340805640) (lf 7584194667) (lf 7584194667)) (node (lf 3473789) (lf 1044949475913236548) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597587) (lf 116557561364538) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 9150593952646429409308) (lf 95668988559498) (lf 95668988559498)) (node (lf 62127843385361) (lf 1008918473831350348) (lf 62127843385361) (lf 62127843385361)) (node (lf 136905708339384) (lf 5903633720499123699724) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1187857) (lf 1026943867054456839) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 1008900881645305900) (lf 1466515) (lf 1466515)) (node (lf 12765570287955625001034) (lf 138000118136840) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3375389) (lf 747678907909849108) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233353) (lf 6040272920) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 1026920777712959542) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130500274633703462) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440987) (lf 828759099599880230) (lf 3440987) (lf 3440987))) (node (node (lf 87046200935750735069642768) (lf 8412490002516081475612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113813212455107) (lf 8412634137495366893632) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584211051) (lf 792716001010696200) (lf 7584211051) (lf 7584211051)) (lf 109960491499544))) (node (node (node (lf 73735) (lf 918839882200645643) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 819749697295401004) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 720652912099065868) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14027202705) (lf 126453166243942) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1008906378532044854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 792710508083281932) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 7674566193072293806102) (lf 3457321) (lf 3457321))) (node (node (lf 86871821664394) (lf 1116998268757737496) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 105560230330426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257891) (lf 1130534359763107882) (lf 15638257891) (lf 15638257891)) (node (lf 3359079) (lf 909828291207708714) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 900805692213379100) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 105560633196608) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662171728) (lf 87966836064264) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918820095219302428))) (node (node (node (lf 1155085) (lf 1008916277022687304) (lf 1155085) (lf 1155085)) (node (lf 909359) (lf 864785692495446060) (lf 909359) (lf 909359)) (node (lf 102762974726248130400518164) (lf 125351439925338) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1008892084880637976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 7527172402059630149686) (lf 4094124061) (lf 4094124061)) (node (lf 53332690051153) (lf 1130488178931875862) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309887) (lf 7674566195271317061658) (lf 3309887) (lf 3309887))) (node (node (lf 88521223348365) (lf 1117004865827602456) (lf 88521223348365) (lf 88521223348365)) (node (lf 7822338331541218279556) (lf 1008922871206674490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 1130534361507938372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539313) (lf 127555160703024) (lf 3539313) (lf 3539313))) (node (node (lf 1876141) (lf 8486367050803601473564) (lf 1876141) (lf 1876141)) (node (lf 8117504253868195217548) (lf 1116998268758130752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 12348751880) (lf 2056403) (lf 2056403)) (lf 94561892663303)))) (node (node (node (node (lf 286739) (lf 1008906381418037302) (lf 286739) (lf 286739)) (node (lf 19864616968) (lf 8486457122796149047324) (lf 19864616968) (lf 19864616968)) (node (lf 1958095) (lf 954875277229064268) (lf 1958095) (lf 1958095)) (node (lf 2023607) (lf 6124985642184786214924) (lf 2023607) (lf 2023607))) (node (node (lf 81605370723245044590002182) (lf 116557561544788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 8265096202707324796972) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 1117019159479009382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 12282159251) (lf 918834384642424856) (lf 12282159251) (lf 12282159251)) (node (lf 106115288670369) (lf 9150539923744552026166) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430625952) (lf 138004279803930) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211601) (lf 1044926383752790048) (lf 3211601) (lf 3211601))) (node (node (lf 14966595743) (lf 1117019159478976536) (lf 14966595743) (lf 14966595743)) (node (lf 15638077641) (lf 7517061178) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 675621309442588680) (lf 7584194661) (lf 7584194661)) (node (lf 3383707) (lf 1071964470836396100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 123154631229498) (lf 872488965) (lf 872488965)) (node (lf 59926672416811) (lf 1035913683316555804) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553901350691461298454544) (lf 9150611993433217990732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 761917) (lf 6493947545257412608012) (lf 761917) (lf 761917))) (node (node (lf 5435957261) (lf 123154631311456) (lf 5435957261) (lf 5435957261)) (node (lf 12416606357) (lf 1026915280557473836) (lf 12416606357) (lf 12416606357)) (node (lf 1810525) (lf 138002265882632) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 792714904183635988) (lf 3522845) (lf 3522845))) (node (node (lf 50029859676187) (lf 7114014744) (lf 50029859676187) (lf 50029859676187)) (node (lf 1728707) (lf 1035927977370370102) (lf 1728707) (lf 1728707)) (node (lf 1603345246266892356) (lf 137999850078246) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3277151) (lf 101166210547750) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 113263322349706) (lf 9150503900445091135552) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584210991) (lf 82469277843464) (lf 7584210991) (lf 7584210991)) (lf 123151744958475))) (node (node (node (lf 4899086345) (lf 105562445135936) (lf 4899086345) (lf 4899086345)) (node (lf 15906218125) (lf 918828887084318764) (lf 15906218125) (lf 15906218125)) (node (lf 1745107) (lf 1026937270790029396) (lf 1745107) (lf 1745107)) (node (lf 141303889002688) (lf 1044926382410612748) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812127763) (lf 136347495776267) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 100063074795574) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1130525561656688652) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 747680007421476886) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 1008916274136809496) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571876035) (lf 109957203165242) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407277777063) (lf 1130517867491098672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359083) (lf 7674728333653995716650) (lf 3359083) (lf 3359083))) (node (node (lf 1400995) (lf 1008892084880883740) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 1008911876761583680) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792527724592) (lf 91265370996744) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1008892084880637963))) (node (node (node (lf 81000834017446539126980612) (lf 109960491827272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 864785693569187884) (lf 11745452199) (lf 11745452199)) (node (lf 120960574963860) (lf 126451354222682) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260685) (lf 7453367388276404027404) (lf 3260685) (lf 3260685))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11658630518499585654812) (lf 8412616117599299239990) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 53332555735073) (lf 1130500273559961622) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473729) (lf 6494019610548032061466) (lf 3473729) (lf 3473729))) (node (node (lf 990879889489084556) (lf 116555346771992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 123151745499194) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117020816129425608) (lf 138004280197194) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408249) (lf 107764488273988) (lf 3408249) (lf 3408249))) (node (node (lf 1368103) (lf 7527172387765978988572) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 8412634141893413404744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 936856480001851400) (lf 1728691) (lf 1728691)) (lf 864785695783780396)))) (node (node (node (node (lf 1138821) (lf 100064887177270) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 1008892084881145884) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434573) (lf 954875278302806092) (lf 62127843434573) (lf 62127843434573)) (node (lf 1693419988264583256) (lf 7231790286609372577804) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695889) (lf 123154631229530) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691792317210304249880) (lf 137998105485324) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3424537) (lf 693635712381304852) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 1026920777309929496) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115221553312) (lf 100062672404534) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778806307) (lf 1130500274231050272) (lf 6778806307) (lf 6778806307)) (node (lf 3424597) (lf 127555698163744) (lf 3424597) (lf 3424597))) (node (node (lf 999887088878043286) (lf 6715389547731715719196) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 50032947060803) (lf 8265042170506912530496) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 792714901499052040) (lf 7315693613) (lf 7315693613)) (node (lf 3506559) (lf 1044957173300052048) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 819749694074175532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085556937) (lf 1117004865827897420) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056413) (lf 7674539165976971395084) (lf 2056413) (lf 2056413))) (node (node (lf 3288604689) (lf 125351439925259) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 16846225416) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 7674755343157132083220) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 918839882200645656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1116992771199991862) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130534359494672422) (lf 15906709733) (lf 15906709733)) (node (lf 3490145) (lf 7674728331454972461094) (lf 3490145) (lf 3490145))) (node (node (lf 123708011454609) (lf 7527091322972686172188) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 8486457142587358347328) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 765696601867108360) (lf 7449927759) (lf 7449927759)) (lf 9329000472))) (node (node (node (lf 106507) (lf 105560230330379) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1026915279751823404) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 116555749605460) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 774704900767711256) (lf 10403094675) (lf 10403094675)) (node (lf 4094124075) (lf 7822284278442500816950) (lf 4094124075) (lf 4094124075)) (node (lf 6510338079) (lf 1130491477332590612) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 101165136805910) (lf 3506477) (lf 3506477))) (node (node (lf 51129237020685) (lf 109958679560216) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747322053) (lf 109958679560250) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007335) (lf 138004279984176) (lf 15504007335) (lf 15504007335)) (node (lf 3506539) (lf 909828291610361904) (lf 3506539) (lf 3506539))) (node (node (lf 12013854883) (lf 85769423634460) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301381) (lf 1026926275271098432) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 93464394285064) (lf 974931) (lf 974931)) (lf 1035913683047514123))) (node (node (node (lf 112711552835717) (lf 112159514902604) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 1827027) (lf 1026943867859796064) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 8781559983183671934988) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670547) (lf 900814488306286616) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362526767) (lf 7822338321638029361206) (lf 4362526767) (lf 4362526767)) (node (lf 12986944727638820388896) (lf 137998776336406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195205) (lf 765696604954247194) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 125351037190168) (lf 2214846491) (lf 2214846491)) (node (lf 1892553) (lf 136347495645242) (lf 1892553) (lf 1892553)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 127557308973136) (lf 3506553) (lf 3506553))) (node (node (lf 88859811120685952352403462) (lf 900805694495195164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 8265096218100487585864) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 1071964470836232200) (lf 958549) (lf 958549)) (lf 94567328989228))))) (node (node (node (node (node (lf 155653) (lf 100059450884107) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 8486421093999130017820) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712335) (lf 9150593976835685220424) (lf 1712335) (lf 1712335)) (node (lf 974903) (lf 122052099637256) (lf 974903) (lf 974903))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 8265060173910305767468) (lf 4362477613) (lf 4362477613)) (node (lf 135254830104726) (lf 1117015860944126048) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178773) (lf 6493929535256949604372) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 1026915279751708696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483359) (lf 9150503894947532996662) (lf 483359) (lf 483359)) (node (lf 123709890896033) (lf 1130496975293464602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 127555698114586) (lf 3195211) (lf 3195211))) (node (node (lf 253979) (lf 123152416636952) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1117015860944044090) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 138004683096174) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391869) (lf 909834882774548548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335435) (lf 109960491499578) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 8412724189696705167388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395921) (lf 112157300310092) (lf 53331750395921) (lf 53331750395921)) (node (lf 140754200477928) (lf 1044916486805815308) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1695903) (lf 7516930059) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 94565516918828) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 137999044263944) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 1044923084412551188) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 109955995090968) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 1008906379203444790) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130525562998865952) (lf 15369789603) (lf 15369789603)) (node (lf 3342681) (lf 1044957170078826528) (lf 3342681) (lf 3342681))) (node (node (lf 35736342700049) (lf 7822194192156302082076) (lf 35736342700049) (lf 35736342700049)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307430383788) (lf 127553281097736) (lf 130307430383788) (lf 130307430383788)) (lf 3892510731))) (node (node (node (lf 1220741) (lf 136347495383051) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 8264961094718503436332) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1117009263874228308) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974959) (lf 7231844329804901122060) (lf 974959) (lf 974959))) (node (node (lf 14026940557) (lf 126450951569419) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 918834384642457654) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 1130491476795719692) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 6272586621870053474326) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 1035933474257109016) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 1008911876090232890) (lf 55531042086981) (lf 55531042086981)) (node (lf 1612353545167495266) (lf 138000118513706) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3457381) (lf 1071984265803972646) (lf 3457381) (lf 3457381))) (node (node (lf 1008911880453079184) (lf 819740901202378780) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827885064449117683724) (lf 1026926274868363328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407076245678) (lf 101165807435784) (lf 131407076245678) (lf 131407076245678)) (lf 85765799510027))) (node (node (node (lf 1269899) (lf 918844284475113544) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 123152819290202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 918820090991050776) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 864791191127326774) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321375) (lf 1130514567077117972) (lf 15101321375) (lf 15101321375)) (node (lf 3211583) (lf 6272613645666841002010) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397525) (lf 1026932871938015256) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 112157702848570) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835916005) (lf 130854232694894) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457393) (lf 882802289893998640) (lf 3457393) (lf 3457393))) (node (node (lf 15369347235) (lf 864776896402423836) (lf 15369347235) (lf 15369347235)) (node (lf 121509793800333) (lf 9150620994035402981440) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 127555160375304) (lf 2023635) (lf 2023635)) (lf 1116978477548142603)))) (node (node (node (node (lf 155659) (lf 954863185889493046) (lf 155659) (lf 155659)) (node (lf 19864616998) (lf 954848888949997596) (lf 19864616998) (lf 19864616998)) (node (lf 14966972619) (lf 1035937872975020104) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 1008922874092453972) (lf 647185) (lf 647185)) (node (lf 4362477585) (lf 918828889500385324) (lf 4362477585) (lf 4362477585)) (node (lf 66526426865737) (lf 1117018059967381604) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326229) (lf 1044917586854330388) (lf 3326229) (lf 3326229))) (node (node (lf 10256632912558071889926) (lf 100059450884120) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362575921) (lf 8486457137089800208438) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564941984) (lf 1130517866014703642) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457357) (lf 127553684307994) (lf 3457357) (lf 3457357))) (node (node (lf 778271) (lf 125351842578456) (lf 778271) (lf 778271)) (node (lf 48933703852041) (lf 126450951569466) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 765688905285599240) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 8781587035567761784900) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597603) (lf 6040272903) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1026906484061798428) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1008918474234003532) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754200363192) (lf 7453160222693544607756) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1008900882047959084) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 138000520839176) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391773) (lf 1044926382947483668) (lf 3391773) (lf 3391773))) (node (node (lf 10330573015638421454868) (lf 123151745237016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161584323) (lf 1026920778115612726) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 882806693175001126) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919787536) (lf 8486276978811053899804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 8486421113790339317824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929871) (lf 101165136265224) (lf 62129856929871) (lf 62129856929871)) (lf 112159514787864))) (node (node (node (lf 188423) (lf 954868679756480523) (lf 188423) (lf 188423)) (node (lf 11879686285) (lf 819749697698054188) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 1008922872280514644) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 6272640659568023879692) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1117019159478976523) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 1026920777309962294) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304989) (lf 1130500272888872972) (lf 15101304989) (lf 15101304989)) (node (lf 3522857) (lf 720658409657204758) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 918844280247222296) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 105560632983610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643239) (lf 138001058758704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408231) (lf 101166478983210) (lf 3408231) (lf 3408231))) (node (node (lf 3422904355) (lf 918820090991296540) (lf 3422904355) (lf 3422904355)) (node (lf 121510062301387) (lf 1116998268757950528) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662171696) (lf 127554086502408) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 954848888546885643))) (node (node (node (lf 42334217805837) (lf 1026930675532202056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 125351842578522) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1026906483658555416) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 7822320307239519846454) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 1130491477466808342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 720660608680460314) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 116554273030168) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 116555346772026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 1130517869235929162) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359091) (lf 1071984266475061296) (lf 3359091) (lf 3359091))) (node (node (lf 15369347205) (lf 864776897476165660) (lf 15369347205) (lf 15369347205)) (node (lf 8707800064226900869260) (lf 7822338331533634011208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 15570763784) (lf 2056371) (lf 2056371)) (lf 94561892663307)))) (node (node (node (node (lf 548883) (lf 1026920779927552054) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 954848890023739420) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8265096220299510841420) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 116555749425163) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 8412670155297269645356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287234073) (lf 1117019159479058534) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079))) (node (node (lf 12282224791) (lf 954863182198259736) (lf 12282224791) (lf 12282224791)) (node (lf 141300197695665) (lf 1008906378532306998) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 6494019613846566944800) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 7517061144) (lf 10671579287) (lf 10671579287)) (node (lf 127557309112516) (lf 136347495776314) (lf 127557309112516) (lf 127557309112516)) (node (lf 7584194637) (lf 693635708220506120) (lf 7584194637) (lf 7584194637)) (node (lf 3408255) (lf 1071984267817238596) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409359877) (lf 125351036928007) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 85769424027676) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901350691461164236816) (lf 1035940071595622476) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1711431637323710524) (lf 828747003226963980) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214731785) (lf 123152819290123) (lf 2214731785) (lf 2214731785)) (node (lf 1466517) (lf 9150611975841031946284) (lf 1466517) (lf 1466517)) (node (lf 6510321755) (lf 138002668584968) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 1044931880505704468) (lf 3178785) (lf 3178785))) (node (node (lf 50029725442067) (lf 7516667928) (lf 50029725442067) (lf 50029725442067)) (node (lf 1859779) (lf 9150620988537844842550) (lf 1859779) (lf 1859779)) (node (lf 15638241507) (lf 1130525563401519142) (lf 15638241507) (lf 15638241507)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 819740897981153308) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 954868680159297600) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 127553415331848) (lf 7449960551) (lf 7449960551)) (lf 123154631229464))) (node (node (node (lf 4899151881) (lf 1008911876090232843) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693907596) (lf 954857684640153644) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 6494019602851450667020) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 136348770959466) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 1116992771199549494) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130534357749841932) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7453250300183650320406) (lf 3375405) (lf 3375405))) (node (node (lf 51129237069837) (lf 1026930672914726936) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747289283) (lf 1008916274136809530) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577798375) (lf 138000521166896) (lf 16577798375) (lf 16577798375)) (node (lf 3391851) (lf 882798991359115306) (lf 3391851) (lf 3391851))) (node (node (lf 1466531) (lf 1026906483658801180) (lf 1466531) (lf 1466531)) (node (lf 130305886871749) (lf 1008911877164236864) (lf 130305886871749) (lf 130305886871749)) (node (lf 958563) (lf 127554489204744) (lf 958563) (lf 958563)) (lf 1008892087766876188))) (node (node (node (lf 95118293082253) (lf 1117002668079775816) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 864785693971841068) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 7517061210) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293453) (lf 7674755338759085572108) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 819749693805658136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362559543) (lf 900819988146356278) (lf 4362559543) (lf 4362559543)) (node (lf 53332287299617) (lf 138001058545686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506497) (lf 828755800259641370) (lf 3506497) (lf 3506497))) (node (node (lf 990878240020267148) (lf 116555749425176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646787) (lf 125351037190202) (lf 1646787) (lf 1646787)) (node (lf 136355080093896) (lf 1130534361910591562) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424633) (lf 127556503666756) (lf 3424633) (lf 3424633))) (node (node (lf 3691372583) (lf 7822320292945868685340) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 918844282260521032) (lf 1695823) (lf 1695823)) (node (lf 1126035161941164210) (lf 107758045659144) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 900814492802809900)))) (node (node (node (node (lf 1204357) (lf 1116992771199516683) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1026906483659063324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434569) (lf 954875278705459276) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716307144792) (lf 7453151215494289850380) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302667) (lf 125351037190155) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1008900880974168108) (lf 105564995961004) (lf 105564995961004)) (node (lf 12691900407449987383320) (lf 138003608412254) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3490073) (lf 6272613642368306118676) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346069) (lf 100062672109592) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750441873584) (lf 100063075057718) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181492323) (lf 138001058627616) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 1044942876427452448) (lf 3490133) (lf 3490133))) (node (node (lf 1318945) (lf 774704901707366428) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 8412616123096857378880) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 101165002031112) (lf 7315497005) (lf 7315497005)) (node (lf 85771235328024) (lf 127558247759960) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 4630683653) (lf 9329000506) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 7084369473998944649260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556881) (lf 1008922871206723668) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105581) (lf 693631314334793740) (lf 2105581) (lf 2105581))) (node (node (lf 5436088337) (lf 125353654567012) (lf 5436088337) (lf 5436088337)) (node (lf 3691307031) (lf 94565517049900) (lf 3691307031) (lf 3691307031)) (node (lf 6510321749) (lf 138004682096648) (lf 6510321749) (lf 6510321749)) (node (lf 3326241) (lf 936830092259754004) (lf 3326241) (lf 3326241))) (node (node (lf 85232590831888008332066826) (lf 954868679756480536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150531) (lf 900825483422728250) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241477) (lf 1130500274902138922) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 882796792335859750) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649808) (lf 7822239228152575868956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 51132727140421) (lf 954868681233039424) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040902862) (lf 101165404733448) (lf 16040902862) (lf 16040902862)) (lf 136347495104519))) (node (node (node (lf 221195) (lf 105562445267008) (lf 221195) (lf 221195)) (node (lf 401455) (lf 1035922479140782124) (lf 401455) (lf 401455)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 765688908372852748) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 819740897712504856) (lf 12013707411) (lf 12013707411)) (node (lf 4094124059) (lf 864791190053584950) (lf 4094124059) (lf 4094124059)) (node (lf 6376087631) (lf 1130494775867523092) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 127555698081814) (lf 3522861) (lf 3522861))) (node (node (lf 85837127663781805736280084) (lf 1117002666804314136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 1117002666804314170) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 1130534360165761072) (lf 16577847527) (lf 16577847527)) (node (lf 3539307) (lf 101166881636400) (lf 3539307) (lf 3539307))) (node (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323589) (lf 1026926275673751616) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 127554757672968) (lf 811091) (lf 811091)) (lf 85769020735499))) (node (node (node (lf 112711552966797) (lf 1008918476045942860) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 900814490588217388) (lf 3288719405) (lf 3288719405)) (node (lf 1728663) (lf 9150612004428334268512) (lf 1728663) (lf 1728663)) (node (lf 3244303) (lf 127552744783884) (lf 3244303) (lf 3244303))) (node (node (lf 14295408787) (lf 918828887084204056) (lf 14295408787) (lf 14295408787)) (node (lf 532535) (lf 918834385582129206) (lf 532535) (lf 532535)) (node (lf 123710025212113) (lf 1130525562327777302) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227973) (lf 8191120065332397817882) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 7114276888) (lf 2214846487) (lf 2214846487)) (node (lf 1695939) (lf 1026943867054456890) (lf 1695939) (lf 1695939)) (node (lf 58830516477995) (lf 138003608223832) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539321) (lf 15570763864) (lf 3539321) (lf 3539321))) (node (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 954873079682203720) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 111056580591624) (lf 991351) (lf 991351)) (lf 94565516541963))))) (node (node (node (node (node (lf 286725) (lf 100064886734902) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 918820093004709916) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966989007) (lf 1026930673720262728) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 15569977352) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 116557561413716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 8412634126500250615852) (lf 3288702993) (lf 3288702993)) (node (lf 53332287332425) (lf 1117015860944175200) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 828744804740546580) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 94565113888792) (lf 1237015) (lf 1237015)) (node (lf 450591) (lf 954863182601158710) (lf 450591) (lf 450591)) (node (lf 141302345375905) (lf 1130500273828397082) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244363) (lf 7453367395972985421850) (lf 3244363) (lf 3244363))) (node (node (lf 6375596059) (lf 123152819290136) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 125351439925306) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355938164155175485482) (lf 666609712007053320) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3416479) (lf 1044946177378304068) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 112155286781963) (lf 1597579) (lf 1597579)) (node (lf 95669055742090) (lf 1008892085552283676) (lf 95669055742090) (lf 95669055742090)) (node (lf 62127843418129) (lf 112157702963276) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153058410315186360) (lf 8781316788803793485836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695919) (lf 136347495645195) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 1116987273641672748) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 137999446966280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 6272640663966070390804) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233365) (lf 112155286781976) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 1008906379606097974) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130534359092019232) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 828755801064947750) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293657) (lf 774704903854850076) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291233317385855918090) (lf 918839883140268096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 1071938082556772360) (lf 1957999) (lf 1957999)) (lf 9328607256))) (node (node (node (lf 13221666949) (lf 136348770959418) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 8412535047308448284716) (lf 11611234445) (lf 11611234445)) (node (lf 1008921229322158224) (lf 8412724220483030745172) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974943) (lf 7453205258689818394636) (lf 974943) (lf 974943))) (node (node (lf 11879587985) (lf 126453166194790) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277862) (lf 954863182198292534) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241755165) (lf 1130494775330652172) (lf 6241755165) (lf 6241755165)) (node (lf 3408169) (lf 828747003898052630) (lf 3408169) (lf 3408169))) (node (node (lf 86871888846986) (lf 105560230330392) (lf 86871888846986) (lf 86871888846986)) (node (lf 55530505150469) (lf 1026926274868150330) (lf 55530505150469) (lf 55530505150469)) (node (lf 13208400242012121219110) (lf 1130525563669954602) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 828759099868315690) (lf 3506533) (lf 3506533))) (node (node (lf 1008911880453062800) (lf 9150404801462079504412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100344827939109294114947084) (lf 1035933474257322048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407076245678) (lf 882793492458504200) (lf 131407076245678) (lf 131407076245678)) (lf 85771235573788))) (node (node (node (lf 1400971) (lf 954873081494143048) (lf 1400971) (lf 1400971)) (node (lf 385063) (lf 7527136367765052981292) (lf 385063) (lf 385063)) (node (lf 102762974726248130400632852) (lf 1117015860944044122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 7453277316283856453644) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 954848888546885656) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 864791191529979958) (lf 4362575931) (lf 4362575931)) (node (lf 123160269275294) (lf 1130525562193559572) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 828750302701420570) (lf 3244351) (lf 3244351))) (node (node (lf 88521223397517) (lf 112157300195352) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 1117004865827602490) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608659657) (lf 138004682702958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3482023) (lf 1044942877501194288) (lf 3482023) (lf 3482023))) (node (node (lf 1876131) (lf 8265006121918684200988) (lf 1876131) (lf 1876131)) (node (lf 130305886822541) (lf 105560633327680) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 107764488110088) (lf 2023603) (lf 2023603)) (lf 1116978478823964700)))) (node (node (node (node (lf 286731) (lf 100064886997046) (lf 286731) (lf 286731)) (node (lf 19864535048) (lf 8265096193911231774748) (lf 19864535048) (lf 19864535048)) (node (lf 16040714443) (lf 109958679838792) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 5682263784414951669772) (lf 2023655) (lf 2023655))) (node (node (lf 253963) (lf 1035944469373550603) (lf 253963) (lf 253963)) (node (lf 7583834161) (lf 9150503889449974857772) (lf 7583834161) (lf 7583834161)) (node (lf 48933972287513) (lf 1117018059967430756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 5903651739295679725588) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856673923078) (lf 864791188308672536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362477601) (lf 954863183674900534) (lf 4362477601) (lf 4362477601)) (node (lf 9445746397716005126304) (lf 137999044771866) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490125) (lf 828753601639006240) (lf 3490125) (lf 3490125))) (node (node (lf 10805829787) (lf 1117018059967332376) (lf 10805829787) (lf 10805829787)) (node (lf 14027399365) (lf 126451354222650) (lf 14027399365) (lf 14027399365)) (node (lf 7315742797) (lf 909804095508938760) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 999906875724726340) (lf 3539325) (lf 3539325)))) (node (node (node (lf 873787397950750852) (lf 6040272907) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 33538393350187) (lf 1026906484464451612) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901283135817486237712) (lf 1026932872340865100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 893021) (lf 6125012663782550487052) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 123152416636935) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 16845832200) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3440925) (lf 6494019607249497178132) (lf 3440925) (lf 3440925))) (node (node (lf 10330573015638421438472) (lf 125351036928024) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235326147) (lf 9150611981338590085174) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 1130514568285077542) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490139) (lf 909828290939273254) (lf 3490139) (lf 3490139))) (node (node (lf 87046201075363972785569808) (lf 774704904928591900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 927853687049044106) (lf 918839884214009920) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 882787994900283400) (lf 7584211047) (lf 7584211047)) (lf 116557561364504))) (node (node (node (lf 319495) (lf 105559156588551) (lf 319495) (lf 319495)) (node (lf 15906250925) (lf 9150404810258172526636) (lf 15906250925) (lf 15906250925)) (node (lf 5704933395) (lf 9150593983432754987092) (lf 5704933395) (lf 5704933395)) (node (lf 17249018049) (lf 828753600296828940) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 7517061131) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 1035927976698921014) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 1130514566540247052) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 1044923084546768918) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 954873077803057176) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342723) (lf 1116998268757737530) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726957799) (lf 1130514568956166192) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424615) (lf 127555698245674) (lf 3424615) (lf 3424615))) (node (node (lf 6644129827) (lf 954848888547131420) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323595) (lf 8412724209487914467392) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510795824) (lf 101166210138120) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 85767946993675))) (node (node (node (lf 80999653353768227677749252) (lf 1035937872303685643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1117018059967332442) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 85769020735512) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 900819987072614454) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018337) (lf 1130494776001740822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 6272640667264605274138) (lf 3408193) (lf 3408193))) (node (node (lf 720662262378037388) (lf 1008922871206674456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 116555749425210) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080093924) (lf 138002265997386) (lf 136355080093924) (lf 136355080093924)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619))) (node (node (lf 1876101) (lf 864776897878818844) (lf 1876101) (lf 1876101)) (node (lf 8707854109071898132620) (lf 918844281186779208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 130854232637448) (lf 1859795) (lf 1859795)) (lf 94567328596012)))) (node (node (node (node (lf 548899) (lf 100062672109579) (lf 548899) (lf 548899)) (node (lf 58827026571307) (lf 954848890426392604) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583256) (lf 6493920523659648335884) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302673) (lf 1117009263874179083) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 954857686116761644) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 136347495825514) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 7453178241490100633620) (lf 3293463) (lf 3293463))) (node (node (lf 100066162565266) (lf 100061598367768) (lf 100066162565266) (lf 100066162565266)) (node (lf 141300197695649) (lf 1026920777310224438) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 1130494776672829472) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 1044931881311010848) (lf 3342673) (lf 3342673))) (node (node (lf 14966579355) (lf 136347495776280) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 136347495825466) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 720657306387382280) (lf 7584194605) (lf 7584194605)) (node (lf 3441023) (lf 127556905533514) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630585349) (lf 125353654517818) (lf 4630585349) (lf 4630585349)) (node (lf 11068316686594672508940) (lf 1116978477548781596) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573325) (lf 112157703094348) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105595) (lf 7231817308207136849932) (lf 2105595) (lf 2105595))) (node (node (lf 3288473609) (lf 1117015860944044043) (lf 3288473609) (lf 3288473609)) (node (lf 1515669) (lf 1035922479409578028) (lf 1515669) (lf 1515669)) (node (lf 6241869909) (lf 16845045768) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 101165002588180) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 136347495383064) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 100063075188790) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 138004279902246) (lf 15369789637) (lf 15369789637)) (node (lf 3408225) (lf 127555698212902) (lf 3408225) (lf 3408225))) (node (node (lf 123705863938193) (lf 7084369465202851627036) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 8265096213702441074752) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 1071939182068416520) (lf 61030076833871) (lf 61030076833871)) (lf 125353654517784))) (node (node (node (lf 79791760533807327459983364) (lf 1026926274868150283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 94564040261676) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 828755799320117260) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 136347495825419) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 1130485979774369812) (lf 6510338139) (lf 6510338139)) (node (lf 3391789) (lf 792716003695263766) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 1035937872303685656) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1026930672914726970) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257831) (lf 1130525564072607792) (lf 15638257831) (lf 15638257831)) (node (lf 3441003) (lf 1044942877098541098) (lf 3441003) (lf 3441003))) (node (node (lf 1859747) (lf 1035913683047759900) (lf 1859747) (lf 1859747)) (node (lf 112713566560397) (lf 9150593972437638709312) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 101166478606344) (lf 958547) (lf 958547)) (lf 1026906483658555403))) (node (node (node (lf 112711552868493) (lf 954875280517398604) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 136347495776346) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326221) (lf 909804096448970764) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046451145187332) (lf 94561892663320) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362559535) (lf 900819988549009462) (lf 4362559535) (lf 4362559535)) (node (lf 12986944728738600517712) (lf 1130514567211335702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 7231889373497756303386) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489035404) (lf 1117009263874179096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503794371) (lf 7114276922) (lf 15503794371) (lf 15503794371)) (node (lf 136355080077512) (lf 138002668650576) (lf 136355080077512) (lf 136355080077512)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251))) (node (node (lf 6912598055) (lf 900805693421453340) (lf 6912598055) (lf 6912598055)) (node (lf 5436465227) (lf 918844282663174216) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 999906875724562440) (lf 991349) (lf 991349)) (lf 1035922479140667403)))) (node (node (node (node (lf 1335429) (lf 1116992772475125814) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 85769021243420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956300009) (lf 7674512144379207122956) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433739) (lf 126450683035659) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 1026915279752085548) (lf 97318457409680) (lf 97318457409680)) (node (lf 103972048137830297449857048) (lf 137998104625160) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3522841) (lf 7231844334202947633172) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768329) (lf 100063074762776) (lf 18143619768329) (lf 18143619768329)) (node (lf 140750441873568) (lf 1116992771199811638) (lf 140750441873568) (lf 140750441873568)) (node (lf 7181459491) (lf 1130514567882424352) (lf 7181459491) (lf 7181459491)) (node (lf 3539285) (lf 936836689329520672) (lf 3539285) (lf 3539285))) (node (node (lf 35736342732825) (lf 7084324429206577840156) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979639883) (lf 8486403099391829803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 882786895388639240) (lf 15906676941) (lf 15906676941)) (node (lf 100059182202891) (lf 130857453863000) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 10000375941) (lf 7516667915) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 7379517379178834346028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1008921229322191048) (lf 1026937269984641108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 8191048000041778364428) (lf 2105565) (lf 2105565))) (node (node (lf 5436219409) (lf 125351842578443) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1116987273641803820) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 1130484879725854732) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 127553281654804) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 105559156588568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 918839882200645690) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 138001058709546) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 1044942876830105638) (lf 3375461) (lf 3375461))) (node (node (lf 1008894837821505680) (lf 819740900128636956) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 954868681635692608) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 882790193923571720) (lf 16040902830) (lf 16040902830)) (lf 136347495104523))) (node (node (node (lf 352267) (lf 105560632983563) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 94565114003500) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 1117009263874408532) (lf 51132995625029) (lf 51132995625029)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 85765799510040) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 8265006136212335362102) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087583) (lf 1130496974890811412) (lf 6376087583) (lf 6376087583)) (node (lf 3309873) (lf 936831191771381782) (lf 3309873) (lf 3309873))) (node (node (lf 85837127663781805736280076) (lf 954875276826345496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377215173) (lf 1008918473160097850) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 138002266783818) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 127555698294832) (lf 3285391) (lf 3285391))) (node (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 9150611986836148224064) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103079349665842) (lf 101166881308680) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 85771235967004))) (node (node (node (lf 6346382602072256233604) (lf 1026932874555457612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 9150485875051465343020) (lf 4362477615) (lf 4362477615)) (node (lf 2023647) (lf 1035951066711900256) (lf 2023647) (lf 2023647)) (node (lf 3260687) (lf 5682272796012252938260) (lf 3260687) (lf 3260687))) (node (node (lf 10537312389) (lf 954857684640038936) (lf 10537312389) (lf 10537312389)) (node (lf 532511) (lf 8265060179407863906358) (lf 532511) (lf 532511)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260741) (lf 828759098794573850) (lf 3260741) (lf 3260741))) (node (node (lf 270367) (lf 7516930072) (lf 270367) (lf 270367)) (node (lf 1892547) (lf 1035951066443415610) (lf 1892547) (lf 1892547)) (node (lf 13355938164705535475786) (lf 138004682096728) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3187075) (lf 127558248497246) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 918820091930968092) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 9150539933640156676168) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 127556905418760) (lf 8121147495) (lf 8121147495)) (lf 94567329038380))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 918820093407363100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040730831) (lf 9150611991234194735176) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 130849266401288) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 1008922871206674439) (lf 139275) (lf 139275)) (node (lf 7583703085) (lf 8486421102795223040044) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769429) (lf 1035953265735155812) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 7674521155976508391444) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 94565516541976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732417493144888000542) (lf 8265096208204882935862) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1153045214564942032) (lf 138001058578458) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293515) (lf 1044942876024799258) (lf 3293515) (lf 3293515))) (node (node (lf 253975) (lf 1117015860944044056) (lf 253975) (lf 253975)) (node (lf 44535120437257) (lf 125351842578490) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 693631310173929480) (lf 1941613) (lf 1941613)) (node (lf 3441021) (lf 936856480538820676) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335443) (lf 112159514787898) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 1008892085954936860) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192777) (lf 1117004865827717196) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477880) (lf 5682272791614206427148) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 927837191354318986) (lf 136348770959450) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466531) (lf 8412724198492798189612) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 137999849668616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 828753600833699860) (lf 3293467) (lf 3293467))) (node (node (lf 48929945329673) (lf 116553870163992) (lf 48929945329673) (lf 48929945329673)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 7453250308979743342630) (lf 3391835) (lf 3391835))) (node (node (lf 87045020344130017658339344) (lf 8264916049926136627228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385788735498) (lf 8265060184905422045248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 720658405899026440) (lf 62129856929895) (lf 62129856929895)) (lf 105557411430411))) (node (node (node (lf 1613957) (lf 900825487919087680) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 8486322023603420708908) (lf 15906218155) (lf 15906218155)) (node (lf 1008921229187940496) (lf 8486511196778003169364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 909407) (lf 7674566187574735667212) (lf 909407) (lf 909407))) (node (node (lf 14027071633) (lf 126451354222603) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675685277846) (lf 100061598400566) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3424553) (lf 828750302432985110) (lf 3424553) (lf 3424553))) (node (node (lf 85772310036618) (lf 105560632983576) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 1035933474257109050) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 138004279935018) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539301) (lf 1044931881982099498) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 864776894657544220) (lf 1335331) (lf 1335331)) (node (lf 100344827939107644646129676) (lf 105560230543424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856716849) (lf 936836688792256520) (lf 62129856716849) (lf 62129856716849)) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 1008916274136809483) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 1035953265466703962) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260681) (lf 1044931879968833548) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 85767946993688) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 9150449851752004452406) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 7231844337501482516506) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 112157702848536) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 116554273030202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915977) (lf 1130514570298343492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506545) (lf 936845485422542896) (lf 3506545) (lf 3506545))) (node (node (lf 1417349) (lf 8412580074508629049372) (lf 1417349) (lf 1417349)) (node (lf 8707854109071898132676) (lf 1116998268758081600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 111063023042568) (lf 2056419) (lf 2056419)) (lf 819749699509993516)))) (node (node (node (node (lf 548875) (lf 1008906378532012043) (lf 548875) (lf 548875)) (node (lf 162730942447624) (lf 8412670146501176623132) (lf 162730942447624) (lf 162730942447624)) (node (lf 1827023) (lf 1117002666804641864) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 5903624713299868942348) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 116555346771979) (lf 647179) (lf 647179)) (node (lf 7583703057) (lf 954857685043019820) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 126451354255462) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 900819985864507416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187618913386528) (lf 954863184077553718) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564843680) (lf 1130525562596212762) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178833) (lf 7674593220167616217120) (lf 3178833) (lf 3178833))) (node (node (lf 10805829783) (lf 126451354222616) (lf 10805829783) (lf 10805829783)) (node (lf 15638012101) (lf 1117019159478976570) (lf 15638012101) (lf 15638012101)) (node (lf 7315742765) (lf 127552744161288) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 127556502880324) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 9328869434) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1026932872743518284) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 892989) (lf 6272586616372495335436) (lf 892989) (lf 892989))) (node (node (lf 3288473613) (lf 123152416636939) (lf 3288473613) (lf 3288473613)) (node (lf 1515699) (lf 1026915280154820652) (lf 1515699) (lf 1515699)) (node (lf 12765561280206010400794) (lf 138001863180296) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3490077) (lf 7231916391796985692180) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 126450682773528) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1035927976967716918) (lf 1663171) (lf 1663171)) (node (lf 1603345246266892386) (lf 1130517866820010022) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3539291) (lf 936849888703545382) (lf 3539291) (lf 3539291))) (node (node (lf 123705863954589) (lf 774704905331245084) (lf 123705863954589) (lf 123705863954589)) (node (lf 113263389532298) (lf 918839884616663104) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584211023) (lf 936831191234035720) (lf 7584211023) (lf 7584211023)) (lf 9328869400))) (node (node (node (lf 1677860873) (lf 105559156588555) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577741) (lf 864785690750566444) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1026937270387376212) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 7453232280287582666764) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 9329049706) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 100062672142390) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 1130517865075179532) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 109957203165208) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 954873077803057210) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040927463) (lf 936845487368699952) (lf 16040927463) (lf 16040927463)) (node (lf 3457383) (lf 1071957877793341482) (lf 3457383) (lf 3457383))) (node (node (lf 1368227) (lf 85767947239452) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 8486511185782886891584) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792661942320) (lf 882796790993436680) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85771235835932))) (node (node (node (lf 81000833945388945089052676) (lf 109960491778120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8486367059599694495788) (lf 16040468655) (lf 16040468655)) (node (lf 120960574963908) (lf 126450951569498) (lf 120960574963908) (lf 120960574963908)) (node (lf 3244301) (lf 127555697999884) (lf 3244301) (lf 3244301))) (node (node (lf 10182728842672787832836) (lf 85769423388696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009373) (lf 8265042165009354391606) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 1130496975025029142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 828753601236353050) (lf 3440961) (lf 3440961))) (node (node (lf 990879889489084564) (lf 1026937269984591896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 1117009263874179130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 1130525565817438282) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375481) (lf 936856486981271620) (lf 3375481) (lf 3375481))) (node (node (lf 125355869618308) (lf 9150449837458353291292) (lf 125355869618308) (lf 125355869618308)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 909834881834975240) (lf 1859763) (lf 1859763)) (lf 864785690750451723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064887128118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58826892337187) (lf 9150539909450900865052) (lf 58826892337187) (lf 58826892337187)) (node (lf 53331750412365) (lf 8486457149184428113996) (lf 53331750412365) (lf 53331750412365)) (node (lf 206716307161204) (lf 828743704692031500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433745) (lf 123151745499147) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 954857686519414828) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 16845283336) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 7674539170375017906196) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 1008906378532012056) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197630113) (lf 1035927976699183158) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 1130496975696117792) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 101165807894560) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 136347495825432) (lf 14966579351) (lf 14966579351)) (node (lf 50033081294923) (lf 7822320312737077985344) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 747678904554258440) (lf 7315693645) (lf 7315693645)) (node (lf 3473791) (lf 127557308186704) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 126450682773515) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865974057410602) (lf 1116978477548830748) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 123709085573321) (lf 1117004865827848268) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 1035953265466703883) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 1035922479812231212) (lf 12349489300) (lf 12349489300)) (node (lf 6241869901) (lf 138003608223752) (lf 6241869901) (lf 6241869901)) (node (lf 3244321) (lf 1044942875622146068) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 900825483422728216) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 1116992771199942710) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 1071947978631921702) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993))) (node (node (lf 123708011454621) (lf 7379517370382741323804) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388921869) (lf 8412670166292385923136) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 720660604922314760) (lf 7449960527) (lf 7449960527)) (lf 126450682494987))) (node (node (node (lf 1138699) (lf 1035933474257109003) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1008900880973905964) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1035944470044786772) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7231889365801174908940) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 136348770959472) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 7527136373262611120182) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338127) (lf 1130488178797658132) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 1044931880639922198) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521677) (lf 109958276907032) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182403) (lf 109958276907066) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 127555160940592) (lf 16040911075) (lf 16040911075)) (node (lf 3457387) (lf 127554758049834) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 85769020981276) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 8486529200181396406336) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 882798990016725000) (lf 974947) (lf 974947)) (lf 1026906486276390940))) (node (node (node (lf 112710479093893) (lf 112156226453515) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071953480082866342) (lf 7527172396562072010796) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 120960574849172) (lf 136347495825498) (lf 120960574849172) (lf 120960574849172)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 10537312403) (lf 864785690750451736) (lf 10537312403) (lf 10537312403)) (node (lf 532539) (lf 9150485880549023481910) (lf 532539) (lf 532539)) (node (lf 12986944728738600517664) (lf 1130517865746268182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 123151745499160) (lf 1302559) (lf 1302559)) (node (lf 1695945) (lf 7516930106) (lf 1695945) (lf 1695945)) (node (lf 59930564976683) (lf 1130525566220091472) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473785) (lf 127556906319946) (lf 3473785) (lf 3473785))) (node (node (lf 6912663591) (lf 8265042150715703230492) (lf 6912663591) (lf 6912663591)) (node (lf 6376005711) (lf 9150503904843137646664) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 127556502716424) (lf 958565) (lf 958565)) (lf 94565113888779)))) (node (node (node (node (lf 1597573) (lf 105557411708939) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 85769423896604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62127843418185) (lf 1008918473160212556) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775456441) (lf 666609716570521612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695883) (lf 7114276875) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 1035922479141044268) (lf 105564995960976) (lf 105564995960976)) (node (lf 52233044189259) (lf 137998641561608) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162395) (lf 7674566191972782178324) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233367) (lf 1116992771199516696) (lf 48930482233367) (lf 48930482233367)) (node (lf 140750441808032) (lf 8412724203990356328502) (lf 140750441808032) (lf 140750441808032)) (node (lf 15504023779) (lf 1130517866417356832) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 1044949473497317408) (lf 3178841) (lf 3178841))) (node (node (lf 53328528777241) (lf 7379472334386467536924) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979607107) (lf 900825485704495168) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 936830091722391560) (lf 15906676909) (lf 15906676909)) (lf 100064886702104))) (node (node (node (lf 1155205) (lf 9329049658) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057410572) (lf 7822239236948668891180) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8265082710607389065360) (lf 116555346821204) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941725) (lf 8781343810401557757964) (lf 1941725) (lf 1941725))) (node (node (lf 10805715085) (lf 125353654616164) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 1116987273641852972) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 1130485979237498892) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 1071984264596013076) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 954868679756480570) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040516) (lf 1130514568553513002) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391845) (lf 936839987864404006) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880453079196) (lf 8264961085922410414108) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 51132727140365) (lf 9150539929242110165056) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407076245678) (lf 909811792090447880) (lf 131407076245678) (lf 131407076245678)) (lf 136348770959384))) (node (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 94565516656684) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1026943867054456922) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 1044928581433901068) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 864776894657298456) (lf 10403111059) (lf 10403111059)) (node (lf 3959840811) (lf 8412580088802280210486) (lf 3959840811) (lf 3959840811)) (node (lf 12913153249393756454942) (lf 1130500273425743892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 127553415872534) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 112156226453528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111478853765) (lf 1026932871938015290) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 138003608961118) (lf 16577781927) (lf 16577781927)) (node (lf 3408241) (lf 1071957878195994672) (lf 3408241) (lf 3408241))) (node (node (lf 15235113123) (lf 7527136358968959959068) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301325) (lf 1035933474525855808) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 882802288551657480) (lf 2056439) (lf 2056439)) (lf 85769423388683))) (node (node (node (lf 7526974222789667537028) (lf 1035940071326973963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 7822338316140471222316) (lf 7583703087) (lf 7583703087)) (node (lf 1826967) (lf 1035951067114553440) (lf 1826967) (lf 1826967)) (node (lf 3293455) (lf 5903633724897170210836) (lf 3293455) (lf 3293455))) (node (node (lf 14295474325) (lf 94564040146968) (lf 14295474325) (lf 14295474325)) (node (lf 483383) (lf 8412634131997808754742) (lf 483383) (lf 483383)) (node (lf 123710025113761) (lf 1130491477735243802) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 909828290133966874) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 136347495645208) (lf 6375612447) (lf 6375612447)) (node (lf 1892559) (lf 123152416636986) (lf 1892559) (lf 1892559)) (node (lf 13355938164705535475754) (lf 138004280361054) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3219847) (lf 130857454469230) (lf 3219847) (lf 3219847))) (node (node (lf 100067236438178) (lf 8265060165114212745244) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449862223) (lf 109958277054536) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 114355115524104) (lf 8121147447) (lf 8121147447)) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p31357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139465583f3015e1952878d0ef19fe33648218ceb194a046448d50efa182431486690e900c6410c06c81472066058c05080a3032a434c87790f3023a348c17f8b190c8e13548788d24a1e718d486290cd063e43cc15d90e1194d43ce65b90c5219a2c6432384d5197643c68738b22a1df33ec650805305fe191c5798cfd21db0de42e250eba1d633ac0948ca0a1d7048408f8ca49a4333e4690811d196943a615a8d06a1a70bfc48d50c1a18a43345ba90c121a633a487480d7022a063c0cb8d0f0c8e135468990e716fd43a686990c5219a18e42f48cd721d22dfc2388d0d16d6122449850e9a1d643a45b550eb8c7243b40b790eaa1db06dc875c93101da275a874c6390bd211c2873c6390c6a0c7c28690b584de42d2869d0432182434c06c903301424396051819519f6191c871c5c119f9434e31c85e908e22dac82190c1218a43342f582b705aa24c45c9848f19f1430656782bb0c0620ec5ba90c5219a18d449890d3063a0c7c16a8b9321c603ac30c8b6b01fe03ec0a390c08c3317d4225848f096a1862871d0e11a2a045c66d50e184da40da869cacf126220ec5ba90c5219a17ac0cd90d3031a05240a280d9036e0adc5bf82d509aa12cc5c985f5092a3f1c22384f6a1a72b3c15d90c5219a341c680831121a609d42ae8204a1bf17ec30b50dd849605d2393c7850e4d436e1c88440a1b3048c65050d78246328a860d0c119fd43562ef85e909051dce3ba8772a18f19fc0484cf399e6410c68347178f0a1c5a862c309218e4312869cd131a0a191c6878fcf1a1643462e38b90a19f297417b8a70a19b431c5a450c9a1922972865d0c7159d432617f8a48a18f0bfc17b8ae2a18b0bec56750c3836e0c7a860c11d194542fe0318227044a009c0509032a17b063483450bba0de0c82821c193208542e603180d902ce051a837c0bf20dd42de08e811919b241a465e50b5880e1702342c6850efe198a859cd030af234227ebcfd7194542c620985c0a15f101c05350ad87f6424a81ec095013640f2855c2b5193d42a61f985c08b73013433e86c1012216e40fc50a7843a024483086cca14b3ffc69f50a38eda1afa850ccef19ba32a484fc119020d427605a80af1939426e35b86658eda199284ccfff1961425e0258108a12b0ff4849cfff1a5919560258654a12302f4048508f817202d4652508d8efe19b27e0c5dd0c663f043b5508b88fe35da844c03f00f91af635e90878efe1b32842c6770efa19aa841c5a91715412620090488cb3024432c8680a10319ec048504980c2412283fc027045141f68348d18a0f70ff47ff8d4c931f263c2d98992a0f31a4408342938526024232bc65707f232ca36ec6dd012141de3b68690a0e31a443b6867a8dbb19f47fb81068cab024433d86550d22043a32bc25d20e232cc04885c7052719fc14986570db941d62bc8cf4a0e7016c02e8d02a0e302f405a8cb2a0df01840b4903ca0db1df4346504181224104330506b8eba1a92834c16520b9419e1048d5aa0cb1dfc350506383a208a2830c77f0cf1417e35981a8a0bb018c0a2503fa07e053c0308cd2a0b7025414c50598122415e33d90558caa1a440845053841234e2828c0d70229413e349875d0d814136346877d0cc1412e35a877f0d0941261e783ae9fdb019c7f650478cae1b0a822c7850ea5410e03180df029141063be8676a07f052c0a6814f19ce334c81ec03d00f940ee1fd90399ffe35ca81bc1cf03fd1d8e2e5865d8cba1d8a81ac6390bd20d74237503380c60522818c359205f133423741db83b2076c2f9465f8ace188a30cc4650e36186432f8778a05b12fc0cf84f6a05704d40ad5029854a0ada813c60b05a2189a812c60b0c9a0b4c313502383a600b2810c28d1561407e0e8803f03dd407622884cf01fe11c280dc4f520331c5c3c287348cb7196c37747198eea1c62392c7250f221aa280bc0e50be51a6e32f869aa02b1e443925013836e1442808c027005214a2148c5e71f89068e14881a3061d403e1388222a01b192c311500b8c2a1cde27a84478ee61dd439b443d887a026422350098a7e18fc2375007803600a41b4500588fe11e407450038c7a131c18d81bea0030cbc1d54fff80ce102419783b09ffb025404c84e49ff7026405181bc9ff318341c04ff78eba1a4a7fac3810aa715242a985f29fe7027c0164ff18bee14c47f7c6330e821dd43c341d383a607542f94fed88160ec27f5c6090c453fa626483ec9fcf17842f684828c5719343154fe58c0e18a27f1c0d70205071626483f0837f071404a81be9fc316843204fdf89fe3f7620284449fb70314188829e9fb309bc2e143ab80ce10241d544fd8a0a140c32044fb89fa13ec3204fd79962129465b4fd5890618347e94fcd80ce0ca47e64fd388060e347e8c32707013f3e0c884ff080a13927e6c3c908020eaa7e5c45708b23f260f681e500593f1e2ff84950c313f1626886409f8712dc1cd858d095218cc3928fc18f221e027dfc58d073616027dec5f50c2e14bc7ddc7710e7f1e1439f4fb9846e3ede31986d70eca1e227dac5e91f6716847d8c4c90c813ebe2f885e303260b1a7d6c4b7073612ba7d5c4b309551e3e3c8878e8287039c0a14fa98bea17fc30c4fa785da0bbc5394fa593da0bac4d74fa388a611540164fa18b2a0a242e84f9f83ee082a30ac5f50c29) (ReplayFast.packedGroup 6 0x45648ae8d27217e08a411580270056051c1d8814b1a5a017c68d830d1a52450c890875d198a19c40364d1b823a456488b81a721fa1ae488a875d19b619c485c806d198901a605180a1222244b466c915700d1336602e805f214901a6888818d02ee01240348d170166346c66c80909a37444405180a104d217046a44cd9a1b206348888d17023a459a034d0d9031a410c03490d3023a336468d4069a26635fc86c8177009201a4001913480d344cc6bf90d902ee026c0248069028e032c89ac1070d261d7433e9168a26702ac89a4069831a01a4899826102ee01248b3809080d305dc0248069226a459c8b4c2610121459e6bf90d902ee01248b3867aa26b04bc364818d0146028405980b71a3e330c82491351a3901a60a5818d0c7218d4034817522d208ac0a282b5063945a60558d7f21b205dc024806d0cde459e3b68691021944b68888d7f21b206340ca8177012a028404d80491a463514059811d00ba09848b380910cee19ec3be876d0cd61acc348912d020e0c2418680cb000603346aa814719ca0a640a590b9045601b46685167832a458e8b191659ffe35ba8b1c0a301420ff46c0914f8aba17126bfd14f032a0ae42da8d332222351409786c90146028404d81ff1afe00ac8a583b11b0245862bc8d6ea29f16d4050809b229e45748afd0631a4d45762da812f0d92028c0508fff1a5a15e48adc5c11a7145660188033198a42e466d514f814602848a7915787fe170481d515584d2352289ac5792269453e8a79111057243640c681770146028404d804903fe009c01581470762052c68e8d3f0166047402e8261012219dc3be86b305f6069a8a7d111057204bc36480a1229e15e46a3c2050aaa351a8a7c2b9229d454e15c9151814240da8a7c0a1040a15742aa8d82a29b0c2414f514b8146028489bc5510b8916d686c818d226e16d4899c0b3211e34622dad137226604bc364818d032a05dc05180a10092082468c91270b6a1d748a1514987fe40ea8a3c2f7158d45167ff8d1ca2871a4c0bb91418092047408651378142025414f818d22720c2489b8195221e351488780a30142170489fc6471a9144f63ae86e6a277443c68b5139812a028405980ab1986092c14e5137a26604bc364818d032a05dc05180a1009216d43ae86930d7244b46918647226b1704692512d82ee026c024811d020e069c065912ca2670aec86c5131812a028414f512f85fe207a86cc0a121b144b60a58146a2570aec67845b584be072402e867d0d8202440fc85410b6a171489550d7815202cc0558cff19820c4486b512ba0763602894d0770d45418600b809120c2194a368c7330da1449e69d912580ca418a33fc1c90cfe0c1c1708647223a344a33fc6e50dd21db439986bf0cfe07e4048854107fe3f6481d5123a246344a887c1d1221d448e1708d488df71db437d512180c2090c112511f87e6425469c911d84de1702842d0850121446e33c8090a23300cc02480b3029a0154077c68501dd445e05980ab1a2a42f46625115819e0334680904319d9444e1708d3aa223019485b510f80ca43a2869c11921a534868758d20a2170124055910aa21b02cc0558d192112330a885c06d00aa4426332866ea20f034408350ff85c2086a873c0c5208617ac2ef90e70599430602e821a8d930c0466b86c921fe4302882d0df04160c0c3bb50ffa086018c2f585df0c6e063483482c7059a42dc12980c50622439a86fc5f521bd0516031863904da0a6404a80c1028a40cc686c0d902e91b2666b904300c60c042f586c92182066c0c6814502c60adc68682d117ce2af488086ef0eea1b1c87f5103824e048466a510185d60a0c18746c98bea335c8218063060243040c6814502c6343486f87770eca1b2486790ff8bd6177c87f820b03e20b3287fc283050e2f9232dc65b0d8d43a61358228a1830c0486082cf21d143f602480b302f6069c08390fba0ee1ada87cc75d0d9d43a666b9043060217ac2ef82c6a1a7048c67550c199ae410c18085eb0bbe0b1c66b90d32086430482190e8a1ef4304874cceb0232336615a8cd8a183048c08e82b519a9335e86090e919ad43d6062829ea1e71c543758674a1e30ad416250ef8da219ce3998672a1cf09b414f50e58182092c14c508980c203041259088a183341c65190c10602434c07586390232048c6748cff031e0b0468082091a0a03140dd817321af092c15046598cb21c52869c93105ee2512860c0eb1a1a0c0285bc1d704e208a2686c5eb059e0ada180c3011a1a43bc66b90c121ae434a686c301033643bc860863900c634348738195028a05d403490e521a642dc64f50e5a18243bc18090e51a19439e86090ef0602343417f90e719ca045c48d50e79632066c86290cd0c8e135459190e719ce439608b90d29a1b410c68650d9a0864392686ccd521b2434a679c26d03fd338630b88158c661dc43c2878286071d94364430186020bfc8604301a1e20c0440b8b1921de4314866830319ae06348198145004e06dc6708b230622135466f8ce50412139466d80a503fd0c0e86090d3060243148668119024e33cc1888d0d102e2c64821818d206633c40a28027041206dc6768b2303fe135405284e519f50c0686083030602205c58c8815218a43346519043031a40cc8348ca1028a032c64e81b7164613546568cb70622)) (q (ReplayFast.packedGroup 6 0x459c6c08d231ffe05340a78d6f19ca33442bc903d0456087a8b3c4a50c8e40e28afd0a5094a35128aec5a916ed0a4e1498d48a2b743848abc2b5058d45561d9842aa2a70464084514b809204740845145812a449e050829ca1ef07340e5859b1f8141e617a911100d240ee3648d7fa166344a1d3c579074d340e03482f52222340c0bb8049032e33bc08e91071afe0bcc0d34d5984c2455269ec11d1afd1b9e3328712826f04dc05180a10dce41ec2e08d5a9a0b0bbc7e0439f84c20b840098015027e0e7c11046e780d20bd48889073026e34ec1308177009202446ac867b0eda1a4403481371a0a0bd40bb80492296356c3738d190c8e35540cb8cf1023a33fe0689153020d1b9e0c882318c8e355209bc0a30142170411882f52222096c09b80690c6a40ec37286e719fe345c18f82e120f22d22372c3fd0dc91b9e0c8813705ea444412d8231207601a483981770092024433e875d0dce191c8938d4505c234f281dc06905ea444483981770092349489181911b0240ec048867d0eba1b9c69ed153060d08c617a911104b604dc034907302ee01241188d131a4a448c0c7819119fa3604068903b012219e43bf86a1225a04fa118c04900d20bd409b911104b608c469e90798af2191c8b2819122891b9684983ff0dc908c68398cd7046234f668b81910527191c6a24231861605dc04a809b05c2190c323823105261b343bf86790122424c372c19122c90a4e141821e84632dd41fe84a1094e024433c877f0d421b343818221043e005400881cd039608ac1178231074604e47e083b30296020c64c4137826e0a3417a80a30142170431a819b063e04dc12d8293039e0bd488880692246344c0bb80a1009207fc6b282b905820c1c67e86e5023a03443b6907885270bd48a8806905ea44448398177009216bc048867d0eba1b9c33b877d0d66066c15c83070b52335c5e382e1026a34f40d382c121ed04de31a819b05ea028c05085c1063e4444034829305062f245a58be5043235246818647026e04d417f8d45032e33bc87ec11d21f90a4e17a9111014602842e0825b0c6a066c18f806902ee0124186907305262d2c5f285b7224544e633b809085eb028c05085c105e9438e2a78d5899d30b845b842f585ea16d613482651a710bd667482f5031e16d4050809b21c634e46928d812272418c6a4513980d2344c02d8177009240ec04886790efe1b34350809505c2072410d822b207e04f4896c4a52071438e67485b500d2191c6998d0f21c63514170912d22670ff48b2512da1c635140e480691a1e016c0bb8049012219e43bf86cd0442447e2bc9164a1c7028404d90629a0334041048d04a1af15e45ba4ce985ea063c2da8069014202cc05a80ab016e33fc6918d251a32330c68f91212092345c33fcd1d05c215e42528b7485eb0bd405180a121c60bd42da864719f516d617a819719da0824678911500d233a48878cef05c216d402d8265032233ac0598177009219fc67e82210d9a1dfc7ff867919ea0ff4048467f832e0bd4676820919e244548878cef19fa15e47ff8cf48b6b028404d81c7039208a467742f58bd6177c08282f50b6a44b4166867ea1270ff48a2467f85760994034817701460124104909319fe449c6838d050622443c86b88070cfe340a849c209057609940bb80a30142012402d911f1a3244e489d81c905c20c1c37286e70eda1d7435f85b903f2424c692511f8412064488f91331abe0c446aa5143a21e34f289ac0ff08e944b618485b505ea447c89691328ce719cc3615133812a0284104829f1aa944b60c880950142082414f8d18a24f343c0c88cfea23f134c08290d4a1b30bec8a345b58142028c2da915aa1a72b6c17f8b408b6b0bd468a81910c8e34ca17ad0d321b2082408285eb0bbe0b3417a8069014602842da86c91a0a443c2e08d131ffe42ca2dac177023a02cc132819b01460284024863500b6034488390fd0d261a443ae876d0b6a19f4372831f01220c1c2e082e1026a346c2d5cb190b562c6a869d0d900d20bd408e817700923404068910721a643f43488cc5029605343b68cdb0dca40f41228d2704c2445e1708306a1b301a415d8d0121b2053466d82b51a55445605180a10b8143660348d01023a05dc050809b009235fc170915ea1a701a4680805b05ea047405981770142026c024814f034e35fc35c82e10eba349c3388225045600c40364d7f81a2016c6bf8138a0ab052c0d390550d6d35fe82a86a285eb0bec184811d016601a40bb804905ea16d4680805b220e1a34349877d0eba19ac33e90d3012201a4680805b061202cc04a80a104fa34a48448299198a08ac0188d7ea1a70c3488f8d288b6b01a404a80a1041216d414f8d048b6b05dc104811d0166012402d91070d261d7433e86c1226216d2849c5410b8935fe0a7806c9a37443c6a445b582ee028c05091270392097c04881f920f615042e28d5a85eb0c240cd80690c7205c417a85b500b618e40cd806902e2012408e81770b6a441c10486910eda1a8c068814b014204e468d91270426444a68dc0a121c916d603480a10412439468242f580d2052c08e80b3020a05dc0248d0100b6034488386930d221d743b6867d0d4604e409d909300b605dc2f585df059a431417a839d012101a60bb80a30142026c0c685b521b235fc03491171a2a) (ReplayFast.packedGroup 6 0x45b488e86431a7211fc15d82cd159d45b626985eb0bbe18d423f82cd218a2d2418f8fcf126245840908d74a2d70c345a444a7a13606aa0e5d06704c2060c00b805b0092024433c867b0efe1db435086cd0e061a4425381cb08fe33d40688109024235b2253d06704c2016c0c18049012219ec3b68691002e103c8b4903d094d45a6024864301a204240908d7ca2cf09b42e044a7802e103c833826100b6060c02480910cf61db434882e11a620e6432184a7193332642dd5161a11633da64cc20921c5129e13784a68c8711fc67e43998306016c1cc44a7881e01a42f585df0b8211fc86a82cd19fa0aec40244a18132029414e41cb85c209840c1805b094e12841cf85790746088441d821f0766166c00881cd039608ac321813902960bbc0358fc1193200fc0425083a1062e328afc41320791d4e3a987850f261922890c405082635e2833cfff002e01a46af906722420ff488f8065216e42541048d4d04d64352890d06704d2060c00b805b0092024433d876d0d2244848888d4388fe33bc06881090242350a890d067002e348c8878017030609a402d8049012219ec3b68691224234c6024847f19da034408481211a6144861348049012219ec3b6869108fe08246a9c0492256354c67881210219435631c8635081e139405380c9018a1442691c26900b6060c693847f1a45419e00b8d5f1a92019485b8d391a36419a6afc4131abe40f613a85c09abf104c64d82f5207934f612d82651a51348e1cc8cee9937104c88e439981a20aec32a40179ffe34f486a8d811ade005c05980b50156348c6aa8cd1026635142bc82e1073209b47ed8d5e873302dc6bb8d810732194e2d68b908733179c2ef8b8b00a215841c88b56826709ac8904017a1aa35bc69e90d51b020ff402d8049030609a404886790efe1a843668703002e44446a2857905c2326c11080110271005e69e90d51b020ff402d8183009209a404886790efe1b3469980171a8a15e417081c90441005e86a8d331a7a36041fe805b030601241348091002e08246aa401780ca19e43bf86530cee1df433590d500b601241359121044a08a4668822b038e00c487b806d073204cc00b515b81320a7a886c067221943567ff90d4a29f0ca406083f0a21b100406480a6a1ef00c40384d5d8622357286acd3d094a191c6b94d3d9a7a1b9413782751aaa41e61048d32a0e715042de4ccb816a02ac665503d9a76351e1048d269a7b1b9413a826f094a3ffc6604d038e1e10b267fcd2f04123542660cd4d041234b2372c4110b8119fe0328273045200ac20683b085eb09cc2e0413780ca09cc83140698142028c0348137015602dc17a8cc11a1641242e0907885eb0bd40c8818f21a90bd609b80b30156330c05b8d1f20920bd48888d17222a349405a8d1900d218e42f585df0cfe348c0cb910d22b605ba09bc2f50146028409b8fff229e41e209bc06905ea444483981770146028402481370dca063c0c89107207a024433c877f0d421b34381914f1ffe0a4c8b0915f19f91b9609b806905ea444483981770146028402490f7032e441c88a86e51ffe33fc68186a10efe19e4048916305c22dd469e85b71a49340e170813c99ff028405182f5220e01a4888907302ee012488f8d0301211b9688a90f7032e04dc03482f5222241cc0bb80491a8e1b947ff916301a20b845ba813f0b6e1a8c692876d023a1a4467f46e59a8e445405080a305ea43dc8838197026e01a4888907302ee025402480910cf21dfc35086cd0e061b947ff9161a25a457e06882e1027d44b667a839f074d351e88a80a101460bd487b9107032e444488f8d46a1ef0bd487b80a10146441a87bd11505ea40f409b8069222241cc0bb8049012219e43bf86cd0d4241cc0bb90f7027a0b8414950f782ee025414986e505c22dd481fcfff19cb191c8b046e59a4a40fc170822b027e004410d46818d02024209bc06905ea44448398177014602840248137031e0644883915f207a0b8404886790efe1a843668703222a3ffc3728ce521ee034409c50f7993641d63238d6e993712e41708579094a129c1cf821f04420e8c64d864305de43da672ccfb094a33d2372d12d1b0104de17a8177014602846728197026e441c83a914b1ffe453c17091631a7a1b928b1ccfd07fa33d269ec0491a79452e888914f223d441e888914f1ab141d609b8ce5032e01a417a911120e605dc05180a10092024433c877f0d421b347ff914f1a06441c09c801101a2088483a8cfca20f339409b82e11a0719ec3b686910cee1df435982f52222340c68b4137a20e445409b86e58dca349209bc14b026e02540a7914b07fa3ffc8448ccca297053c81f824b19a5447e85283fd1a91441e17a9111223e35646728197223e04d40a5806905ea44448398177012a026c02480910cf219ec3bf876d0d421b3438186911a8e3ffc8838d251a3a0e7c2bc83a3043e0ecc035822b0106330a883c1330296065c09b8177029e452c8448cbe9a8f01a417a911120e605dc02480910cf61db434880a11a2e33bc08e91070572351a88fc2f5014602848a74ce585ea40f4888915f00d241cc0bb804905c209840488ce50cf21dfc35086cd222a04e4008822122ce447c6c0503d814602842e0914922c533960a582f52222457c13082e100d241cc0bb8049012219e43bf86cd222a))) (q (q (ReplayFast.packedGroup 6 0x18d417a91490b5633a468d83fd223e019485b91651f9e0c7c849847f059a0c348694d1b9a92019485b905299d308c41cb8d7907fa33967ff8d6a8b5741ec6ad42f584620bd485283fb1abe351217ac3f305e90e9e09b8d3a846308c41cb801700b601240c18ce52222096c04886790efe1a84366870319d216ac12d818300b60b84417813f027a348400880cf01a2052c10d822b045e3ffc1d3912d0c8e11fc68d43a799ce334c02183a69a432dd48ae8d788b5733a40c1805b009208c4672911104b6024433d876d0d22352400b8d2120e90e9e061807c872f005c2f585df0b560fcc1fc83f5074e40e41cb8fff08fe34b46af82cd19ea34c617082bb158d16ae674801700b601241188ce5222235640c180910cf61db434885ab0b8e191c5bb8d1b05c234822d5cce919ca44446ac805b009208c40c180910cf21dfc36686a1025e16aa672c18319d216d402d8049012219ec3b686910462339432382091a6234ca672cce920a608c22d5cd4922463392118c13319d2005c02d80491ab616ac0c1826900ca42dc0488d290cf61db4348823108fe354a674cce91a8f104481e4ce98306016c0248c9904b6024433c877f0d9a1a846748c99082217041398d46993304cc208903d193234a26a1c2311ab533a61708ce5802e016c09f8b7700220a1c10d45aba22633946ad41338266444413685ab07e6452c2e09149002e01a46a18d1a8b57060c2d5813304da444400b805b00d201246bb85c1220e024433d876d0d2235bc674913e9aef103c2088d7720eb191c68d4d778822100c6bc4ce985c220bc32380a7019235e22d5c1830b5604cc136805b0092441c048867b0eda1a44674903d1adf09b4888801700d2346c6908d4385c220bc86a4d218092350a68dcd451b023ffc17090d71add33a668d85ab026609b48888017025e01a467480c5014e20bc323912299d3134c3238ce89a3716ac8b381329a0b43ec0d545ab830604cc88884111ab2016c0248091002e45dc32385ab05c233968ae8b748b57103c6a241338266005c03485eb0bbe060c67283f31a0a139488e84e71ffe11fc166916321b2346c84a82bb0b55346e6bc91691afa3f3c34690eb1a4a1df48414d059a0a45248998d809a0b0fcc88e4ce58306016c0248ce5081e44742da80910cf61db43488d3119ca04cc207818300b601240348017223a16d404886770efa1acc27284e709a617ac2ef839922c23f3c23f82cd19d6348486c81aa99cb341488e91750266341488e85b5002e3ffc68d8d7705c233945ba4d7780d2348e3238d771a8a03248314d1b8306016c02480910cf21dfc38186cd0d42005c6bc8d1b2072032417081c9073e0e84417813d04360ecc035814b0456020c6694d058266104420180d59aee191c6bc40d3874215dc2bd8645098a03540698d0499a31dfc381413382660fcc1fc83f5223a40e2099c1830266105400b805b00d2012431c863519a2139488e85b5012219e433d877f0eda1a8436687030d2245a46988fff08fe0e6489685111a460314831c06504d6029a6bdc067075d3346207813382660e9e1fb83f522c904ce6bd911d0b6a45d47ff805b0306012404886790efe1c0c00b8cd10716418c09983a71af9418e1c1805b03060124048867b0eda1afc33c877f0d42005c1918013002a0e048bc813e99a33ffc33c877f0e061a840c1801700b6418c83a82e1027a052c1d3806919d233446b250759ffe04ce33c877f0e06005c02d81331a35418e33c877f0d4219dc3be870f0cc2060c00b805b00d20124003801300aa04fc09d82e10296450c68d913b19a303148b843a7874e41d2099c6471ade35141d08133076e33426bdc04908220fcc02d81830b6a02448bb9063071635ea8bcc54105fe07e26bdc6471af545de33c877f0d9a1a840c1805b2072346c1cf9176a2eb34cc3238d38a0c73ffc33c877f0e0645d483191778cf21dfc38186a103060fcc04c809f002e016c81c8d1b07420b841d983b5076e04f46b48cd30296010403f506387e6029404f801700b6191c8318d6f074e35128bac6790efe1a8433b877d0e1e19840c183f30132005c02d80690092001c0098055027e04ec170814b2286346c89d9171862206ea89dc4150c7218d4286913b033e31842d4843099d3105431a86390a1a005c6c08d251a3613bc67450838d6606aa68ac0670761330e2d690828397347487e8cf4802f005c03485eb0bbe072c05480b3016a02ac05b8d1922da0b846618061081e45bc7ff91711f9e347468a847f223a0b346758d2522e70aec2bc8acea2e3103c26985eb0bbe35ac84591611a5e0b3415d911d159e15e46bc516f84da029a661cccf1f9e330a68ccd191f9e35428b6d0671f9e345c0998cc2a0cf333c0998d408c8735240998cd283973ffc0e5439787f240f481c421f870e10aa0e5d06705c2060c00b805b00d201240e583f309ca139c10f847f19ea35b4068812102121a3434986910efa1d743b686b30d9e1a8c09c8397207a35cc1fc8d6b1f9e34740d5814f061a33346a6806104da43521cbc3f304c234b40e482210b6e08246b9911d1a99087e00b9067039601a41f984e509ce0b84130818300b60ff41fa8397073a2d8441d8643207a45a46bc847f0d1a1a4c7e7843b0efa1d746928d211722029c35986cf04da06ac10f82891ab5190e1f985eb0bbe) (ReplayFast.packedGroup 6 0xe7a099c183193604ca09ec13d075e0e7c10985eb0bbe0b3466782e10b6a34b467a8d73009a072406882bb159e16cc0fc86c30e661a5408745b585c217ac2ef82cd094516ae4d982fb138d128e00b8ca7194245cc65d43af802e0ebc65143b18c8a0b6416f84a2875f42d413785eb0bbe04f416686390c6a18dc1098411074e4354272806107da14441708805105e20ec41382fb0736357441043a78bd6177c1668017194e32847eb8d30827b084c372813d073f35fc66b413d802e32c465d82e10af22dd423f8fd68213005c65840d38e061b3435084a5002e329c64b81c905c20e7c1108109027e034c09e4231802e329405d8cb28427005c65441cb84de0a7a084c21b0022072409f8d2d094a34ca06ac75d0d11005e7ff801680d3171c2164017802e1b2408482132222072c8218cfb0212084c88881cb00c601a40a480d9019603541d89043002e1b246ac8049046240e467a8ce31a7e046402e83a70b6e02421d3c04920ad08c608482132222072c03180690292036406580d50762410c00b86c9072e3564024863500be1a0c118809107f60ff41ce83f519ce36046bc81191f9e0c7c692830d127908c600b86c922221a0c024867b0eda1a4411885790d1908c633d876d0d22012434942138212035400b80690c7218dc1d780632086052406c8213030e05f40998cf119fa33d46758fcf20d233dc1f68cbf19f2171c1db910312cd084e06a8cc1021216d406a83af00c6410c1d880690292009c06580d904620e9c10986430b560ff468d4643a17e08ac02f806300d2052406c80cb20ba052c1d890430092024433b867b0efa1db433586910c8608248ac806d048a3312321c04919e2337c6728d28874f018c034814901b2032c014905d0296410c1d386428d830c340d34693a2a6339a346d15319b91a0e6748cfc872f353469d85791ab508c60528229072d0426208903d0822035400b8069075e018c821905d0292052c06c85c104e604240468187031605f40998cf119aa33bc675803320d23f3c67c8cbf22c2440c117838b2215042606a8411075e018c82180690762052406c85c104e6032c69e804904621a0c6938ced19b634b402e811902121a4c3ae867d0d1a0242341c4110b760824341468d8bd6177c16680d5002e1b2431a83f5073a33fc6908fcf063d1a0e06a90e28463104411885bb0a9e34d2118c0d5075e018c8218069076205240658d3d041203546a6912b19e208c402f86548947128c24f8fc0876301a405980b520fa332a1d7c0171a010a4e130825b1a75035637280690c7218dc06a8683222209b41498cd30396105403383af0762453c8b746839ffe1b942da80d5002e1b2403480491a1e018c821905d02920a4c0a580290196036413586431a1615e46968cf519c6072415d8033023235b4085868d0d261df43ae86830d8203c40fc84610a82359c1c0838f1ae1342e8218d3f19de061c1d34643809233f46738d491a72061c15d80330232072468f8d7d0d1a1a4c3be875d0d061b0407881f908c215046b48381071e360a1d3c06300d2052406c80cb2086005c364804900be0ff42bc8d2719ba33bc08c82bb020e1a4c3ae867d012202cc0558d1720d2331a149c639074d072e00b903a81ab1b9400b8d19052604cc06a91111ab20294372911119a6410c04f80690292009c065905d02960fcc2f585df19e60ae416381cb221a190c67b8d4100ba19520e5c099014a005c3648fdb053e0c246858d130af2072a689ccfd21fa3492685ccef21fa345a669c0170d9201a46858d13221a42ca06acd1901aa0a4e052809f002e1b2403484052242102c6858d6b029215e401382291a8103563728d19014a01a4149910d01a90a4e00b81330dca16d4052809f0d9201a468790430292009c06580d904520e5c05980ab0526334c2bc8d1d20d23332687c0170d92343c6894d19814a027c3728069081e348c68c8149004e080488880170d921554149903f1b05348e00b840f02661b942da80b7014a027c0348d192086052401380cb01b208a47ff839787e6005c3648049072e0174048867b0eda1a4468f85791a5a33d46728ce29a3f012467e8ce719ca34e21cbc3f3014a027c02483971a4e33bc02f82bb012241c48504d19802e1b246898fff1a1f443c8594cfb830e33f467a8ce98af233ba672c2bb213d334e692906919a51b9613786e4999f09841328d26874f018c82e814901b20e9c0534643802e01a405980ab016e347c66790691a150e9e06080c502e90bd603182f4872f005c0348d091a7e0bd683f81488267061c0c58cfb2086343a027c7690dee1bd41874017809e04cc05a80b705ea02cc00b8d191a85005e09980ab016602dc8b682f50c8601a46918017026602d405580b705ea100c6a88d7920ce0b845ba857919c90bd617a8407223a04cc05a804f074d0bd609980b7015602d46a89067009f0b840998017009e24a2118cd4d07f63552099c2310266005c31a82f5072e45242d58ce905c22dd42db8d811f9e0c7c6928c99861a2d021cbc231072e09d48544397872e04cc00b85eb0bbe18d46a28c989a5f11fc1664c999a5e41e464c4d2f8462326410490ac872f0bd411883f3072e005c2f585df207a0b846978fff1ad60fec8b0908b05760b345634d459f9e11fc18f82cd1a43436486942f5846204cc00b85eb0bbe)) (q (ReplayFast.packedGroup 6 0x17e423147319f4e3e92298c5f70a6114b62fb852c8a5f17dc297472d8eea1d32363c7750d8d1a663ba86988e471dd43a046bf8f0a1afa36ac7850da91aae3c286aa8d0f1db434347018efa44e237bc77d0e011bd637b86f48dbf1bdc36f46db8dee1b6a365c6f70d951ac637b86b08d3b1bdc34e47218e761ce238dc73b0e591c5639d871a8e1b1cec38646af8e761aba385c7650ead1c0e3b2874e8dff1d9438546f98eca1d0a2eec7910bb91bae3c887508dd31e443a446e58dd61c8a371c6eb0e291b8637586fe8daf1d7439846cf8eba1c8235cc75d0d711b363bf86f88c671e3431946c98f1618ca35fc7830c651a963c086328d431e24319469f8f0e18ca2eec76b0bb90bc637082f08d270b840c18261060d1a46303865e8d1b1824313467b80ca403a33cc0c71fbd021603080848103018404043ad80ce0eb2114c0650451088e0328222844b0194112422780ca089a03fc06100fd01f6030807c81070184041414380c6050a0a0c0630281051e03181468cef005c84c466d802e32d22f5c0171965177e00b8cae8b6b005c64f457b802e32722bbc1290351128e0c7905087631d9436b43af87c213f21d3c3150c8216740f74397817e018403f807d037a086c0dd42938c9e3ec2118c18f0229051602e818305c2051409c421b8c9e3eca0e3c5a107cd05260148380828b088487c86a482131ccc37440d38c7a0c6a048c77d0d3d00561cf801501a6005c0848cb100be063482e8163029641a482180171956328484e8c9d193e096c0258187006e0514036866d0efe19e433b809119660fec7e78cb6828b005c115822f217e32a2084c017196200540849111052618d418f80d300be410c00b8cab211e3284652804b030e0c340a28c9f019a045c0a48195196e0fec82c4149802e410c650804b20aa41720a2c017195232ac64b86372172036464e8253206608bc8678a69032a293c2bb857b076232da084c0171962034c82185eb0bbe0b3431a8015063e34840978301073a017c69e9043038e005c6538cab211e328465282bb030e024433d876d0d2242ac0668117020d005608480d32086018c2f585df002a06340a4802719e60b1c18890e6802b034c821812f0bd6177c00a82c702890056069812f002a051618081092222005c6588ca9043615e465d413d80520dba00ac10904da034c00b8cb1043632ec00a813d00c606542da4015802e4444654857907fa09848218ca1009632940be805f04da32cc11880910cf21dfc3668703059e0514115821d002a0e8c1db90e51939086e10d828a8213034c0318109031a052401390e901a6042482185eb0bbe0b340c6905d02c641a40978301208617ac1cb82b6873f005c65643978622348400b86390c6e329c6588ca119520aec1cd8579072e32ec85a83ec8213034c82185eb0bbe0b34084439789462b5a0e3c04b009a33b2084c12f0602410c0318017194e32c46528ca104ca05f415d8109197615e4654826b0452009c81981950279042602f804d002e09bc85a8cb304620fd4048867b0eda1afc08481f9038e07241148ca8821309bc83940d381a64444084839f04ea16f42a88d1082130ebc08480d32222351c00b8cab196232ec1cb8fcf074d0ebe08483af01a5195e062826d05390ebe062826d075e0a7a2e2c18f014d0ebe00b83111959086e13685510b79042600b8cb101a6042431a831f04350a160e781ee8437444400b8cab0d26457c10d41098212034c14280171976005c8888ca905c215e45c88cc30aaa32e2142c28501a609b4858428b802e32e2142c3af01a6444485a801719520b8434640d381a6191209bc2730b89034e069810882672d2c17f8ae481a7005c653805b030604cc069828b050a3f3c34181370d86195c7e780170bd6177c65985c708fe0b3465082bb0d130bdc56844a385ee1a2209bc13301a60a2c14284a3026e3f3c1d3868289473f3c0c1805b06121a0c25186c30caf019400b8ca7009a195c11581d1044d128e3418fcf0d860e9e00b8ca919660b842bc90d0872f005c09e428b802e32c409980d30d860a14145801719490a2e69e8017194e1a0c05c83fd002e1b92142c0d3075d086e00b8cbb195232942bc82e122d504de2f585df072e444c6ad8b490c8e43146978d5481a704dc88a8017196204cc25186a104261b0c1708fcf026634f40c1805b002e329c1d38fd7196e01340e483fb01a61dfc33c86e30122086c1458b4084370b840c1805b0612445c15c8115019604fc352875d0d9e0a1410d46a1802e329c31a8133063e34f4350821305c21b2400b8ca5211e0c345a48b41073a1b961cc847f19411b2609986c3802e32aa33ec67d01211a8631a8133063e1a4e00b8ca9195632947eb82e11931128e09984a28cef0fd484844a39a7a060c02d8017194e32cc6548cab009a02f41fa82e10392024433c877f0d421b3410d822b045e3274030803f094641bc05f8c9f00fa033c0a5813889470b8431c86350d1a104c28884e48267191400b8cb1221e17ac2ef8677059a128c88a81328d1b18d431c850d002e3f5c65b8cb3194a13bc5b84689959e2b1c1cd8ac28d07005c65d44a3802e32a417084a28cef04cc051911d032e0eba322c0171945190e0648403014d16d60648405014d0ebe00b8cbb027b191c65b4133a21e04ca038d08500e104ce09e81330306) (ReplayFast.packedGroup 6 0x17e4446437190da1abc02c86ad0fb2016c0ae819b0e360dc444e88ab1a1e144446384390b2621fa44ec6af10da1ab469d87d890db1ab43ec84b911391ab635688b710da22ac265889d00b6017c02e88c70b22230c6a185170eaa1d64391871b0a5a33ec19c8cfe8d5b21b445586ad1196192c1b885691fd521b644e805b00be01742598d2f1a661caa42bc46f0bda14fa41bc37100be016423b8d6b06720d6445b887f0b2e0f1a3dbc8370d5a232c32682f710ad0f0e061844286e31ab446583c30c9622ac1b8888d097635fc075886d090a34a444e441d865e0e021b8c3c30c7a0dc466243c39afe03ac436805b00be01641e188ab1a6212c43db888d099a133c43f87d9113a1074697872b0e5e1bfc35883c50c5e057a698c3711a6233fe662888c8feb0b5434643c38d5a232c1e187f51ade0bbc17587d910ae06dc16a831c878721b47eb8371078622dc2cf86411a6217a4237888c878721b47eb805f00b233fc32085870b4221fc46388c3067e0f0a67fc37110da17a467f846f068222326b7c05f00b201744638595050e08ec36986eb1add3f5e26387b711190dc61b88d31111a0d8445b833919ff230c2c5851719fe35c62968d678e461d52699c70b1ae11c267d2846886e335fc43f83710e12131469943c3883e33fc69e83c28e130ce402c805f10fe359c1e387090dd6360602f805d1ae10dc643f833900be016444684c106e2359c1e3437180b6017c38490151b010d9e1b3801f06e13f3e3508fc18cba17427d4c0c301013e9e19483689aff21b46bf888d1a63016c02f8d311b013e9638a86c89b07192c3204d31918e1cac385805f00ba35ba3dbc4b11a6222ac68784c909961ca443f889d0fb21c6419e844b0f6e119a698c05b00be34c46c0ccfb11391ede07687b69a6322743938735090a12c426a8d3109e935fe02d805f00b222746a384b1099a131c43f88ab083a34bc39586ff1ace0f126bec4d5096613da356c6ad1af31dc486f46ad8d5a22dc82288c31aef162c67f4d738e2e1cfc29685db08c51ab602f805d0d5a1dc48228d71918e35be4618d438b12350a69dc05b00b234ec0ae4d5386c211d2356c6ad10da17ec6a988ab092218522c0c58f0d4a1bac2c04d6d8c220b1a356cd5311561ab42fd8615090e22346afc35d1aab11442394d538d5a354c6af8d551ad70d7423b4d698c9e141a6b3c593118d357e2638d55911a355430d4d538bf621b46a986149abb1a8438585829aa71ab4245888d1a93131c6a3c45108e1351637586d28d5b227435684b9096a3512356c0eb00b601646a3862f0d5a057c6a446ad9a9a1ab26a3cd531a8e1f646acc2e9106d355624787b69aa7227407585f500b6017c02c86a50d9240543578cfb02be35126a8c69f1a9b1dcc86f4d498fb2351e44e80eb01fe22343db848f1a5135163ec80ff111934b669684649a8716a42c04d418c9e06dc18e4d3d8dd61c2269dc19f0f6d34e622386149a6b0d748044d3381fe1f62698c427118d34be26a84ac9a5b1c543bc86149a53016c02f8cfb08961ca4693c71908c934961a486cd0e21348e3b886149a431dcc23285d90c29347e2108d1d8b260f1268dc5230a4200b2680c4bf1a01346620a84f499f712d467d4d17836a06bc0534d138ee63ea2688c2890475343e02d805f0962131c44e8cfb1119342e40a861499ff017c02e8cfe9a071dcc3aa4d0180b6016417681a102b933fe28b858299fb193c3204cfb889612ba67cc061017e029a67bc04100fd33d66bd8d1506520712678c15500d933be265817499db064c06f81408a1f16841f745098a1e18f42844ceb83260452674c1870576041a673c0d9031a058c0a04ce583de0a9c15b4ce3853a02942204cdf81920a722adc5570ab617ca66ec5290be5336e030817299af133c3204cd58666334e19885f2999f13f40df4ccb88060e02662c45108dd1e16127878499870c4c3204cc1889612a265fc0c9053d32ee1c7838099730fdc3804cb78a7615d265ac2ff044132ce0188387077a32c602a8cafa21201ba656c197022932ae1378298995309bc14e4ca7814206ea652c2632101328e26686409943114481846b5a11a1ad264fc75706d9327683b909699370ef40374c99899a11c264bd06d212d2b1e15785f2887f100c21f425184a219020b5c0c302d60f7c03f4967864e0da2410c02b06d51e460e981ee8f1b1c0482f478b8e02340a3c4c46101e11e1e2088fd08edb1db408a43af80fe0ebc0e0478587c202023c1c6f50c651e062c886be8eff0c9c1c7836c8efb1c3c21547759fde14b23b6c0e1056d0a461ad859d052214fa3b5c32706d51d9606183dd01011d76193836c8eaf0cb419585f28ea300fc12883e5010105160a881448e9f031c21f474d81a2043a1cbc03d02d20e5a3a4c61105890b2e83b810e828b033c0a242c385861794165407180b201c22dcc2670b71051613081448e87017487f421f816e087a1ccc26507311d0606791188e7701648854739899e400a399c05921ed015602480548273016c09c421d80ba087209dc05b027504fe02d813e80db016403643a380be0e8a0fcc04d03f1043e025810e8217012c085410d80960432083c04b020d0e8602f83a0874b017c1d2406f80b201ba234c5f908d1119e2fc846688cb17e4232422180ba088230bc5f50c2d186e2fa861a88c7)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2438a87210f3e12ec03080630f56066c3f0816c8f5712ec033806109f21f9c2688809101a112c3d584628fcf12ec030806302e61f8607590a910191e961d382ff101a04d40a584e70136024c03187a50f3d1eae1de83b51cd51e960de819f1dc90e9e83f82d5213a0e9c3d587a50faf0bfc3f347a58ffa1f843eb81e9102616443d287c105d21f7425c880c8fbb17ec67047d78ffa1f8404e802303fe0c440f487a50bfe0ad430b87710e7e1fe43eb859121261f723f0c09d004607fc40c8311056a0184031816d0fc21fe672082e10ff11ff6030806504a6161c31f85a10b3e17d477087fd0bae17fc40488130f8214bc17484c51fdd1ff630b87710e7e2054849887d0ffa1f5a40ac7dd11021ff617487d28f570b5484e88050bfe1eac3b886168f570e9c3f682b520fe0b5484e88050f4a1f142ff809d00c2019401180630e7e07fc30b877706061eac12982790622082c3fc82bb1cfa05340a88e288f57161c2cf883b212620d23d2c2b500c20194031816d02e60c4429cc63f04a50e9e16a909d1f8e41fc04e8023074e20140ff85390f9220c43d587cf0ee21e9441447cf80c2018c26780ff02e51f2603080631a251e9638b85ff00ce018403187ab0976121c3bc87210f4a20bc225861908c603ac0b681730336134427c8827076a0ef471582bb1c9d14e63cd85f50f8a0bbc29c8831097e20543d5c5ff0c2d1e6e2c7883a8a731f142ff879b1e4e20a4417864f0a721904264882700d6019c03087a5107603b41cd8e1a8f37193c2ff84c7105e190429cc4b905de161c67043a785aa427483f87ab074e1e6c032809d004607fc04d809300c20ad44508311037a14e426487fd0f921f3c0358e531b16082472547cf80ce01943e08ed30f9d228672088a08f3702741158093053a1e6a3fcc06100c6389a3cdc3a70c7a41fc16a909d0f560c7c10c87fd0136024c0308063056a1f743dc81bd098e1324448888101da01ac70643a7a0fe0b5484e87ab05ce08ac7e3879b06220e9c29c82190ff114e604e802303fe01940318eed1de208246dc43a78f560b8418a864100320c4404e802303fe08ac0308065056a07bc1d385391a42397c032806302a201ac7408ea505762022729c06100ca394c0a88eac9a4301943f082871e8d1fe640b87dd0bfe0c5432085870032008c1d388810fa71314670479ba0fe0b5484e87ab1d361e6c74682e7045634843fc87d3026a226440684bf21311f4e17380650f821f4c3f085ff050e185c6708f130eee13c47e04e8d84321ff23e4c7c9026a21e23cdc0630f36086415a87b90fba22c40cf8ec11d1a04646db479b80ca018c761806500c63b8c15a8e411d22045c3cd50998bfe33862fa8ce09d37193c115809d01260a7418f4e4180ca4264720814f02a23a6a720d09900c20194709814d1c813f1e03380149a4308ac83e47fd8ffa1f723d5c06100c61eac689c4cb036e05c23d5cd130f5613447704d13813a008c0ff82e70bea166c8568d13099e3f1c690848721631a7c3b9861a9a43019c032881111323b4c4584d13a15a166c17385f500c2018c0b980eb01fe3f1c69087b31022123c689869e9a4317d424386c90d3e1c546904fc78bea1eb4405888b102a3f1a856c06100c612c426084bd02e603fc44547ab85ce17d403080630f56202443d8fc70ee642b434f84b1097605cc07f8874a15b163c44050ab873612a2854c489214b112c2324e7d9cfa382c0a78e7e9d033a041708e7ca13b42744224f27804200640814ed384320e6c76982bb1e4d42861cd85829dc3018403182b502e53a3e31f81709c4f3a3c15d8e7d1d82055471345478a8e17ca747c06100c63b8474781551c59427e350865d0b911d8e3b186a0a13b0bfc40e509980c201940318e2f1dc60554748509584a622fe04e88bea127145c29748bf81260a7a450c2ff0f811ff609a88a08ff31ff446785950ff11ff62c4858f0ff922ee45d85910b16233a45dc8bb0b1222fa848c58f102d423e22283eca11713542555085806201548848732a107202c2438810a0ff008404d81149c7305540a68e38a0fb0274049829ca0f719743504d279a4e1a7a7d2cfa508c5342e2fa8d0aa0f30544724507584e2075c10041df84da41c20eec1dd03be17ca839c05d04ae431a838c1cf040132ee1938cbaa0df017c1fd8700a0d30484086506789920f4c320505f86220a6a82cc0c50322029a82bc40308813d4e7a9826b1ec5415601488c71f46040a829c591111940fe298903d9f76185a81dc45708fa0ccc2f9503986e600b2807c5170a59400e0238c9e9fbf340c2bf4fd78b96360632e87769aff387c0908e0a9adf126c37286689ad708247084d5980620edc0374d3b845e01b487790c09a67060406881389a631c84364478980761e22694c46109311a161c484610d0a0152687c0cd01a23832342c68501e133fe02590589197011c01648c78a4a230e30785f2883b102420e47998e361e64395870b0b5215f42dbc5d70c91093e12782a18182020214dc2a1012e0a6a26dc4db0b6e192245bc4d100f605d2455c5ad0b9522763c78648911b1454297487f8a8a21b6374873c906f193432047d9898e33f23dbc4c708dd1ab606c814086e31ab43ec8d591b021d643db83710eb61ac402d80590d5a1f64436815f01d61c6c386870b113a22ac68788370d42) (ReplayFast.packedGroup 6 0x279a8cfc491092a254a8cec1a111d934e669c84f6a33700a468a51998eaa1c8c8075197804e00a411480a51a29464e05080a3232546562c890b0a287115c0164d5d88ce344e38a87448b0735742e985d50b06344c2574d5d8d4a357480a9142a32708a46a6c02b1a291e566a68794a3230d6c406518f818e1112899c5fb22661d528c6c1a102c1462e82291898ebe17228c3c6010b5a19228c1d18318b146165f285ad17bd460e2d68c54981716a42d98c0a98ff16a42d98c7e98af16a42d98c56905f112c417518188b217ca8bfc26900e145f62c58bcca2f703b430c51798142070a223c4470c35161628d85b30b0922762d4889ca2ef0bdc5c44c0d981230328bac4390a0d45ce0c680a6a2e31644319516f8a2e459a8b6cd670a5d45ae2c48c8ca2d30d0481f51678bf63ef28b2c26b053d458e0cf8940a2c3340c6a151598bee45628afc1a102b545762c4858b18f145662c585171ab9454e64a8591191535c62658d708d4f096c35350ef816e43ba1cbc637072d15de0598576a20f162c883502b85d240aa3a9c5a90ea5394e0c28e529103162c44047998b121e6264dc0b1193534be064905699e300dc6784cb3896634ba3a1c0b119651d0613087428e77048c3a042bd80621cea0ecc1d9057943a602390e887430fd41d045bd832a16f28a7c19502813f0601b8fc09b2713446c9514b84de3f6a414c589105133ae06f8cea8f0b030c3c2473381561cca684c05b00be3ffc6845149828e00a482e913f81463bb2124c64b0d1905ae01e816a84470f5c124913f0102007400f8223014a0eb28a1c5db095d44fe04b8099044600ac1d6513b882609cc0535139884213d2899c7730c2d44b67db823aa25720a4822875f0b95448e2cc888ca24309b4102511f8e7e1b1288ec0d7003600a41b691199d860daa15ec2bd0405445e0e78202a22b164429651138ba2360430d510ba09a0152041c0c3010538a60e48e28a16712d485951099eee3dfc2bc8f4ca20f0d0c8075103a206441c2c985911859441e8818c890b2e30d2881c5890b1a162c61750ff952a165462c50b3898613044fe507991ca238424588f09dd742cc83c8eeaa1fb131c23850fb92d612e447250f9819203142844c098b5a16a460450f79026172a877c38b09e610c2875c9a113520d0c4d150e9848214ec873c1d103dd43960ca86aca05712e481550e38a4e00b244ec5fb11390e8619283b50741435e2a78e7c8cf7075c33d45bd881613922ddc5bb014a16f243fc51520a616b443f50d5808201f2868c05b01a2060483050cf8b2e14b2462c5fd0a2a231430b50c58b2e3ef2860c4d102e942e6266847488c712d42258462a16f03ac6a450ad82f642b285ad0c10da241ca859c155029a38ea856c0b919fd42a62ce8fc4a14b178c2f882cc87930f24220509d8312425a848c28905d60c3a841c4fd08893f060aa80ad00dd3e9e266845108e93d2630d8d810b913d1e7088f1584123852789c2091eb53c466c090de9ddb345400a4ee5896a429244ec615113a1dba770c5170b1614ba769c5150a593b0e2668d469d1304747444ac78a6a2b1a6a9c451099a354a6dbc5fb0c91364e2d0807b07e136266c48d951b0a053c6c94d899d8636240a88db69d8705540a68d869d83166429846c98c160b4c3644ead8b3e19023fac64d0fe936a6146830e9b3336a408d8d989d4b1b341a34e9b9bd2047c6d5410f83f2413c0874e639cc6372a746c6fb0e093a067f983809cfb10441c04e639e2a08247884e5f814602640e14d3b83b607fa353c2e1045e1a9c09c8003002234ea353c6a720d61b443388743000a01b2729c4a5027d34ee12b8d3a8e9b06043a64e4b817e059403e4e4188ae0cdc2f94e2984be07e2713c187021d35c60b88cef01b240ca698c5f3081a0cdc1d64d218d421c2c2be4d138e161caa464c2010046029a462c7710e7e14b2392c72502b922c622888a18c2217ca445c45306d522061a0900e8a1b132c28647538b12135444085db0bb21d4c2be488189aa16243cc882e90fb0d046b9445f8bb6117c296480d8a3e203241fc53f008e3e9a41ac5910b52145c6b8857c905f12cc26a84a89053169c28d857c903b168403d8252827b006c09e48198b320bac141823e810b010404247c5863609e42e547a58f4a1f1240ac5b30a891f1611987c503d215b23fecf251e5a15e479b47c5813a008c0ff83a70ffa20643e288c88ffb0e9c04f809d00ce01943fe8f4d1eee16fc46285791efd1ff604e83a7013e16fc04e802303fe1f143fe8f7e90271c8c3b047fd8b4e205a3e2c1f71e691e6e30386c98c9a1892119c6c90ffa21141d388050bfe185c3e285f50fda1e6c3b886bf107e1fb404e809300c2019414e82871cc608cc7a247c5902620c43e487c5097220ba409c4b3105d20467a68e6f045e3d72364c2ff0d9120362b2853e9017107c2e447fd8c9a0e9c04e8093053a0c6a3fcc5f1056d1f5e69884f68f83193434646c98d9220743d2c64d074e1a32364c3a70fae1b243d282ff0f82203409a806500c63bcc10c88168fcf0a7419047e1887214423d2c7cf0f92019c03287a509a221ec44c88b104320e6c7a447ab8e2a118a3d2c7c911161ecc40885ff00c2018c0b980eb0c322262364c7d70f4a1b223cfc4d107d91b261d382ff09ce0b9c2fa90910f821f3c841880b0976)) (q (ReplayFast.packedGroup 6 0x416a96fc0990531326e01c8c9aa5bb074411352db82e205d4031913f01b2011400a8e89865200b26d8cdb11d423a246d04c4783ee311a96cc0cd212d3b2e24389269b6337246d881231d95372608b81191b914b5e1048f62a5ab15e410e513f8056009c89f9032a4772284960923aa5a70ad41cf52d1881e0e02967c2091e814b36152874891430a9445052a99f924af49664ae7a5522b9a966c0f7056d4b2e17b8ac0a5931bac2bf52c7864e3a02962c32725794b0e5df82f716dd4b063089180a57f03dc01652bd854e0aa401652b785564ada3b2c0410ec94aee0518380a5733e743238f9aa56f0ab4016523d84ea08025fcd23d129a12545fc523d891e121c4a852139eae0b847854ae7969a0bfc573520ba426482c91e8c4ca56b2b8c2d98ae0a567184422c82ad0be54ac66f58f5d255f082479a40f9899e3e8c01680f908e11e7e03d879ea55b18442f882c4a5572cfc17f8ad8a5530bec17b8ad2a54f132c6c152a581b603742f952a389a2143a950c1c302d9353e6a78fce9ae3345c05380731ae14a7e2c98ce08f2b1e546db529d899633f294dc5fb20793fa62fd927087533fa467a83a91fd929e653c848b091e23e253cca79092e23f2927c341249d4a1622584b525094a663068560a52f145c2be529585d63382949cf411ed2082470252918c9e06dc26587e0a51f12d42608c22a51b310425b8c1aa51717ec7dd52898b523f5c30d51958bee4652462c339118910ee1a1843aa50f193c94351898e7e462292fc5a924bd4a1e2d18640a50b12ac3524d459a8a08ea32fc6070c96197a941c64b0fc1307694184b5096e3072941cc430982309a21dc34117ed10d621d8435014d4a062678470a4ff146c2bf527d8c1a17cc871c52521c549ee8f2802ca4f317fc9385277808e0dac93ac02b03dd49ce3ca91fea4e3145c2c58fbca36746cc297526f867214c27ddc58b1f7549b60238790a4d70a1c10852698b5245b2933c1630631499622b88c6a4c716642c58abca35313544bf51998b523172879d0f3085545b62cc85f722da46a285ad19924a1424e12b90b49f7718547dd9092a4af0b5c15b4bf586860d045fa4d139a26441a7cfc7470d963e7a36bc2d124ad137e33e86d709bd49861688fe58ace3f9292fc58b051a43dc849525d80ee430292dc067014d49663919052a2db424c409916c8b6f16dc2bf525781fe0ada92ac04305093eae2ec8faaa2db145c2e5822d22da494290ec6bf0dda487276ac1191da947a68f485890b1e162c558525389764762928c5170afd493e7f7900ea49b12ec2598c40a49712ec2598c3c809f013c2e8511fa23e0842924c8130ba1491e28d86050b4e15160fb8544a3771d5c1b551b9a37246ea922c5f72351490e6898530a483120c91fc40f09c948f62498bfca477115c7e45239851a298a91bc6ed220148462ca85ad242148d630482d10c5148ce2058d7aa4630a1c2e54f498b523d22917c4011af548b62109113850e444a915c5a923ed1d8e1448762a4530b4481444aba02a12aa913c7290e32118a912d21b008205ca911c28d0b95488614185caa43f18ec19046038b52180c32451c988160eb22e6c3b70b9930ee8e48c3aa43b0a24187521b82de05cc05f8080a433112c7d652178b52172261dcc3b097a12cc6084c3b982612dc61d48c38a3e230a5f5cbeb097a2fe2845c44b21152a0e90b858d0b1e2a0a90bcc290b362aa2909d21324154856243848b091e25427efcfdf0c2d43fe87f85890b1e2a5a909c489091a300a908c28723ed3f562518fd4a41f12ec25a8c64a41b12ec25a8bc0a417261c4ad848512e9423e03080670126027c84752099f2e3c842778f9aa40f12cc6214f139e623c4c6f452058a36169c2bf5135899e114489a4cdb80c6336a901c1c302e1480625e84b312bd46860b78173017e070a825d1a107dd03c6078904b035147fe2d48db68ea70e6c3a951eba3d616342c78589151547f68fe8c730b1e2a8a8fec5890b2a2a828f9d1f30b1e162455f51fba3f616342c78a8ca3f72af42cd8c36a3f306cc18f45238a46147c7404aab8b12163c55551f79fae437a8c8c59d232104be09784aea3eb1afc376830ea3e732542ca8abca3e312ec2598c3ea3d747ac61a859b157547be25f84bd140947b619483aaa3d7164c2ca8a88a3d347a42ca8591155d47a664485991575479e01e807ca2bf12fc8af51e58c1e149c2f951e3818201f28f0c46f067240f28efcfbb0c2944ce89991bca16317d485851dd8c1a17ca8e1c58b2385476e8ed8ba7098a27928edc4bd097e277a8ecca8f09662a428ebd1d7096612e450651d7987612fc50547378e6e186a81ec58b207a403a8eac5990d7d1eae3d58744a39f130c8e751d3896a130461051d1896a12ec63051cf896a12ec50c51cd8b66180432451cb868635ca8e4c4b5098212ec60f51c7890e2c7a8e2c0bf00f9470e2c78a6ca36346c43a251c189821a828dfc5150bfa3ef27d2c60f05911c762fc8fa48d3b1c7434e812ca373162c8dc51bd8a3616cc2be51bba37616642cb8a88a3772abc2cd8c2ca373163c2c68a84a36f00fc03f51b5942e131460e51b39f76186a8d8c71508d146be20083aca35b165c46251ab85f62c128d4c5170b16469e7f7852e9a43145c2c58d20a34b100422251a3834206744c051a19a2a10041f85163a2c6) (ReplayFast.packedGroup 6 0x4f2470882bb02ee028c05086951fee411c1048e151c2e337c7ed82411c1e384c059805d039238a42dc85411fb238929e6c0b51b094f2e2aa8200a79302849e3d071278b155471153c39c3e35fc094818f1c1d4f069e0811d1c16065c69953c19c1e064469953bf84820a729dec0c50b89043e1fa8325074500360c3804b057600348408655214600440fc400d8016003408753bb9c4a4ee61fe8fff1c354ede2a88e22a76b032470e83f727614ece08a8e0aa76311fc71053af9c3a4eb61c88e22a75705f412d8700a7531d5c46552158622385a905c2c11c2d44a61048d849a67191c710454d8e9a44a469945478a9a151a5fcc38f21ad01ce039817492db482c5fc9215092e12444b653a791ca23a424388f0a74b40a49d1c04302052d1e247849518892b2e5658adf05fe2d12565c2fb05ee2b2a566cb4705f60bdc56652e7a5ce28ec17f8a4e9e2f11e423e81da9d8f3c5c6e181211d8d4d0e56e82ff168539fe0908127025239fa1e8c3d1198523f647e9342a7431844241539f89a20f9a75cd39f1d720ee470e539f877a0ed470d539d9906122462d436f808e0dba842c0ab2109399e1da842d0af239463888cd1074510b61da842c8a07140c3a74d8f9cce39446c7539b832a41725f7cbef12194e6617b939785f62b22755ceb31b460824755539584020b32965c2fb25954e4e17682e51391477617582ed133d305e26184c5182d3bae22891dc9d270bdc411487b8b3a21ea44cc06700c20194031806b1cb238bc1cd8135107522167758e9290f713341b092fc90f30d74662487590ea21ec259887890eb12dc25e88988d4f1a9c44284b710e94e4631e92029a4317dc69052c98b423f1266dd2ef04324b24369480585ee20120e1c06100c605b404d80930386132c66d538f8b3a423c1ad92fca71b027404f85c2900b0bec402538b829e06a29c4c5a926154e1e2ce853ea70b163426286bea3bf477c807483587e20fb419c839510694e0e060807ea7030bbc25f86bea6ff16442e5537d930e10844b4503f8b2240fa9bdc1b70a154de61ee8cf6a5b3061c96c53778a2a1dd29bac0b726114dce243848f13094a6630782cc8c0b4a641bc85748a8b18142a24fdf8a36169c7ef5371883e3f3a977c2e725dd4dbe16a829a9ae735cc6914821803a20829b6c4cd06c211ba434c86900594bfe20992fea49349242984db789aa36da078c0cd02f603c29b5c4cf26653a3619283a31d1a0d227d5c03f1f513b9e776832900293a866a484c7008a11ba74ec4cf08e92d1e5a382ff15c11a060be80bb0d01192626a878f202a3eac3244e998bf2130c35f4e439d3205440a68e429d3338d40aa8ee69d27387c74c814f1d413606749814f1d391ad66c085d0835b02b40aa8fc10d6a06b2728c2091ca13b6615a83209d373a6c094811d1db14da6012836aa6cf00c4036536581a2425a09dc0d102754d8e196836aa6c31ae40d5535f84ca1c029aec03100a94d6e0358908a6af006c9ab535980ba016c717535780520daa682c17b1a0a041a9aac6e10ce94d4e3258510a6a3075c13881fea34346840c7816ea69f0a149a6c2a5059e010c15b43bf877e08fa9a5c26f22b63f629a4c32923910e862e483a124a1081613a8204a68f123c2618d0a885b0fd421653458c963faa3ebc4bf0fad4d063048628920303fc814469d8d3a11a247ed3411202121c47e534395322ab42448908a68312542478a90a67f16a48c48ee0a67b16b4446873f0f8b1d7c3e2533b883e0cfc2e48813219d1b5e15286d6a6732dec17f8b1ea66f16a481e9251076a172299ac2a505894cce7d1846ea66307c4162532f859e40a2996c2e90d7d35462fa82e9098a3542995c5a90bf6146c86f87770e06150a994c5170df214ba993c5a9063e09e48fb518ba31615f21e7c0471d110f0e1e783c2a64b06340a053238b420a6a034c0bd00d14c863688706a63f076c101531d8aaa32ea98dc0cf02f204ea658c389077232c298cc4ed02fe15da342c0330d094c5e3338054a62b12f435f5139897a44e27f7cfef219d4c4e25d84871a7136066c08616a623046408b8dca8f271e4c987c73f20a54c2e143859523ed48f62ae923ca2bf0bb48af5175899245d243fc60110fd4a8e08b930aa52f01ec951528389924a0a928c58b252d475e2c59250a39f473c8eb500f8b16403a986c3911a5d33c60568cf0a0ab3ffc00a4c9d8056415236ec11b19390ebe06183ae87d7012c36e43e987d618fc1f4530b82f64b62984c387006a01528eac5f723a94c1e2fb86bea60b0a5c14a80a6a60712dc34f5007808a401c0815301808a0da297fc26f20b13ad675a8de902323b62901c06300c2480a97ec06100ce0fba97dd2d109054b0608882c890d34adc96047b38a420d5c29f46a7896a130443c40af815e1a9a3d4c7b3092212543d447b38f66125c43452f98bde178416352f7836e33ba97ac44b08cd2fbe17b890a97d72fac25d84c117dd45e604b9178a5e7063481952a99af60052669c61119a5489e0f692a8905f489c41752e982ea05c407b92e8a5e30a944634c13892a304a977c219046d4bb61ab92eb88a611d28c0c60d23014ba6031802ca407024c04d92029d13019c74452e785f60bdc51c52e5897613e214cc093013a0a62971c0c503853e367c686471f214b7e05292dea5c30a0c108505b8142))) (q (q (ReplayFast.packedGroup 6 0xa5665e8cc31c2d042e2a08e2302160a5420e86431c3a4c347e9840305360804287464382164594711810b039638942a08295083a386c6c28e130646386465d80a5053d0c8e2bc841507fa00d41c38eb91d1a14ac2b7429587062fe47088e230216072c712826702ee0e441c78e1d1c320a5483183231c26388402e8658864705dc8318d85006a387466f8bf91c220fe423f8d7f2786015214ac40f0812388470d805f0cb1042e5fc8e110a82388c6c2829519520a7471280a504aa09ac7098cbb1c3200d4085856f070210741918e1b0c86387498682010b3a0fba321c3fd1b0a337c1c38c091ccd042e7118d8507060e4470e8e1f19be0fe49e190d702150a565fc8e111c4636140248177052a190c70e8cdf19d20e3c70c80351a0a384c02e825f03921964710840f014e018c0338e0d1c3611fc1fa832521a2382a32cc38f1c32387c1c18d8503161962682c17706ee418a674c2950a8205dc674840f1a6610447124ce999d2029a321c5411c4605dc2018643072233a6012838097f315040ef46959c2a170e13593be8b7f0a741158d0e8b7316e42088e2303af075c9e545b98aa205dc464441382ee103c209826d0aa22322209c40f197a385423f8f171c1635fc209866120da080c15c81870219154689080c51c1e032470e8e1705720b046828e0a8a8f153c2df42078a8e36141038e151c46101c6b58097226d151e1038e151c46101c0bb80df04ea154446442cb864e2fe2103ce23080e32f4064826f072211041008e17019232fc66185a10539080622084c90889042e90a8e0e81c705fc83740dfa2523842045c0e501ce157a002c0df1c16001404593c50052038c1c093af01be382c0c3802901be36146bf8cdf1c16032c84b810b1fee0fe43338e25261238645fc8e22821700a407183810706037c7058e510196042c84b8cff1fee000498b410b81be35fa071c0050572037c7058027014a081c045c2bb1c21001606f8e0b1ca2032c00283f3081e10242018e211c3638740c4805f19be1952002cd85000a3854014808b070208242dc4005800a387401081770402032485793ba800b00a404583810a82037c7288cdf1c3e3614165810b1afe0e2c70a86951fee038c82386671c22015400281f88597037c0858ff71afe199c2098d6a8117037c1658ff70cce36140458e1101c638549d68e1d1afe104e9e693091c324c7471140e3804e05dc100826d01c5022e6c282cb1fee199c10484131c2a022c100441381be388c1c8838f1afe33a470e410b81be382c0658d7f02150b2e06f8e0b0196389a100c0df1c16012c72880cb00520804136826b1c22384c0c3805d0596420466f8e1d275a0e042a08e27209e38a2100c0df1c1639440658029004205dc65e80a7015203146c28e0f023a05ec08383eb1fee016c00086671c1a015407280e707063fd471140e3a21a38942ae820081bf038c06f8e2504ea3844137910a81bf037c07090051a6508867a38d8481c7037c70680cb004e088473e906b01c6104c2068e211c36394c1708fec81c7088407180e1197a170c2a38e228b87170c1104e7d8442421c06f8e0d03064464708804d00b6038c0708e51005219f49d88cbd07ee156c9d78e7ca10f00840bb80a919be029c2038e1c844300840bb8e25044202a466f80a71c3a10146994fed8452384a110ce2501be38340c191191c2201347288029004e08a470981c905c2421c11085791c363fb4699508780b6394484393b92235446690591188abf15642af85f2a233009c0ff4e519ca209a47124e519ca2095401393b704013946708825f1c260954013822897ff10746c284eb07ee337c711838f1c324c2433486e32296087a32cc04909d60fdc66f87010e1e087c8a5911883af32f478b8e211c3e13ac71281d71c2600ac32c8381263a0e0c70c8fff07f2105470d8eb9223215e41928e508cb33894709826300ba337c20483771c3615e46c284eb07f201241c58c0917fe10c426e8658a21b0fe41fe8e1d221a386a682c187023a4f24682866120da4502682ccdf1a0a01529e4c1870096337c0008003020e41dc0ef855d1c4a0fe41349080a7870134709805d0cc21c049e0c1871c16060c70680df02ee40ca96ac42b22970ecc800511999be105470d8eb907ea10aa857c26f215d442e8948e14a1af02cc09480549a1f098c96a45b9a78a38420bbcd8502ee16e470e8d058716387a674d3091c3105de70f93c91c2216e470e817707ee38840cb8e0b0576064470781951a1e337c279811f19d234120bbc1771b0933a604a80a106120c3414f8e14801b09940064177a1ae383c2dc8e1d19be4f24708817700b600040058e0d0326382c08e910b19d105de71193c91c22099405191191c4a153c65d8e190b72387466f93c91c2201340bb90810cca4f0c98451198b72387466f93c91c2201340bb93c104ce4204332930900aa38640178327071e14ec88c877ea1af16e470e8cdf279238440bb818f031a36147058e0d1a1e016c13282bb07d6082470b93c11c2a452c7124cdf816e36122dccd851c464f247088177014209942dc8e0b0326065c0c78e0d1c42383c02d80b327864f3c70a93d121ae1acc66f50d7a7923844026817720de1c0470d83ff1c4a0e4419790d6a7a30c2465f53cfa79235aa66fc1ab09da387a2dcd3c32792384415d8177021a) (ReplayFast.packedGroup 6 0x42d685a898b0b16264a85ac5910b122622857c26504c23c926b9cd7317a228940ce8982a14f23844fbc9dd034a27da78ac1791e29422e2ca92209ccf165c733451b8c02146a699c0351a65070e16a81c2a10f163c977406987f201a2057c183015d043e1da810e880f03242034e518c9e394280fc245203d32ae0648caaa0df02ac9ae43c388020f0a827c14d2635412e3259174996b05a465a504780b24d62750c4511d4140e681980291dd9408e0619378993b009464e46dd819a1b72809c59b245940162ca91129b93046c6e447e189921f8268fc4bd1a3d3fb627392529faf162c85a45238a42148a7eac4b521150aae15591e49fa70c9c9754fb7871a10fa7a3c04320453c56056938a9d8f06049b24eb98992144431d83e69d6b08bc9b343c988020f22139c27304493a6e264859d08720d6c1f34d739ae6067c0d289ea9ae746744a244f5897a0d0c2438d72888f1254223902c895313d42548415072a4e7a1ecc3d919851a76076869c8f37159c3cd48138b26204a027c593009d3a363c991869d0b3f5c30b4e7d8996404a733c4c1239519662fc86589a5b03b46964e538b2a1f72728c4cb26f5389e2d68e258a2a1512711c2ed0d3d385e70b87b69c43158c3644e1f8b124a22649ce1f192616cc64a4e1f8b5216b46484407880e11123a4c749022920562c5859914e1146e28d88149c3b0bbc03584c51f6e08fa433c28710cd386e2c885a92312403a14ac5ad0529386602e90a69c2f141c7ea850a8bcb17943134e15851a3d72709c2d50491384628a879e9c1f11446a3846f008a1daa3b0c2a524751cb63b0872d0a89383601c834726aa01ba5fdc5b324fd2fd65fa8bfb067e306a705c17b0351380e2c5924e9b574e840889038938f271c4ce82e51335271e17582e7138d366e17782ed14d5361617782e914c11c262fc8708803b00740138102994f025c6534d7f81fa03dc8714d6b808a327a69dc5a923ad03d623080f49a670e2498c909b21ad349e06786849a0b05c401e816e99d3010c01f817299bf024c04d81c0844308641104cdb81ba450a65ec53f0a42412a65cc2a525e249ea65ac0bf00ff00f403f4ca9a57a3bb42f94c09984e166c552404f883e013a5ffc59122d12fe6015822697df121c68548c9804e006c0f748678b2a16b487b9122902710842e4479f8686433a1b1c36321711dfe31e83f08e3f0a946b6870783ce044401647059e9a0b847814657854a0b3c18d831d0cae0b1234ac2ed05ca273a32cc4c301da349a2dfc63b0635071621c81c48b73065481945519d6a154474281271b551546090811b1b3514b64ae8961090e25a224cce030c8e381a209c18d03790c8e2d08440852b164428a85c9102614b2138ce9b1d8d098e228936c84431624902420786720e5494b41f5a41e481c626407d8c7a18ec1f383ef018601f20f9c5f9250907662d0879e83af16542d3851b19b505de1fb818b0e01042e5f782fb020f0bfc490402f817632e2008cfff07d10016002810704ca3842002c011000a042c04c809702ee44347128e230a9e3f62008c107044100160028e0b021602a404c8d850092061c0eb8e150192031470e8e0f023a00bc70882bb0022388a017c1d71c2a00bc87041d7805e361410481d7039e38420ebc10b012e361410481ff1c2100be0178e11020f042c04b93c681c7073c9d4402f857200147058187021602a404c8d85009200bc1048e231c2a032470e801181c61c0484083eb0cc2428c008930903f238642a08cba81c7042c0648e1d000a382c0548d8500ba002c709810721d23fdc70c8667261100be0028e0b0216361408e8e0f018a3c52002c10b1b0a00140628e0f005e04a470f402f81c638440eb802f021600140628e0f01523614024817d04ca1c0402e910f1c25075e08593b50009038e9058005021636140718e110aa218340eb40e3821600140628e0f08fe38840bf80c91c3a0fdc70f84f31b0a0e2c87c802f0152012407181f306f22bbc43381d883e72c841b881d983e61c02071c10b000a031470780c91c3a387c23f8e21005e02a46c280490a822ffc70d81f501c5075e0858097197a11ec69d402f8e3e19840858005018a383c0648e1d015236147118e1f071604a427990d7261212640178e1908b6037e29d877e800b385406f800502ee482c08a410b8216037c10381d91c3a075c1388e1304ea38940528d851c464c742aa8e19083a0c8c70d420783ae09541388e1303b2387402e8e231b0a155432c84131c4107669d68e23197a15546658333222e334c0ec8e1684030abc9d441d783ae38740bb8403014e009471185550722332a0ebce230aaa075c2aa817708222322085cd851c2a388c1008e1d0216384413685550b71042e1008e1d1c2a05dc103810b07f20fd47128e1b04de496a085ce1502161a54709825f0402387466f8d8500924f0402e9081214638a415c800502ee0aec9d942078d2a384c0e4825f1b0a080470e8cdf1c2a012405283f3081e10242088e211c3638940c5805d218e1b442df42019c2a05dc711840304c638441038391088a08049869323053632f46c181e90ae9098e13685551191081e71184030722081c712817720c6384c1318201261a0ecc08581c9052a0f341ed8e1b1c320ff42bc832507461c1438390a30da232d471446438882080422285a119f9)) (q (ReplayFast.packedGroup 6 0x470c5ec53a3a7460ada506c48f14194e8e46493a2a79f26e425e89bea79b47bc5124085810602129e5c51f0c1a1144750911306ae0dfc65453c983ca3e8a53dc4cf01fe4bb423884551f9129de9e48a770b1a29ea9e4c58f0b362fca9e3c5a119454f169e28a07096e287a9e2c4c50972309257dc4c509722bea9e1ca1b096e28029e0c4b918412d2e5a582e505d6297a5a5ca7305ce2d2a9dfca4b05ce2b429ddce7d0eca4bda8ecc4c30982281a7f6c2e505d6296254dcfed23b212d454d53b986aa4e1a9dbd2a502054dce01f804302e9323e9b98c8ea76b2ebc2cd8a728b3f167c67e53738b12165455a4973a6e6312c24a8972a767130461253b1818a0a72647cc8f0b1e2ada9d7c097014a110a853d1b704a5267e85389dd2202267a9d6cfc90a421d828e5c521239502160428392a73f1304501539394da0b9c5a25011a0224aca9acc981090e25ba07cc34f01f14c562cb9314938f271c9ac82e905de293a9c5c02b003e07ba9bfc60f26f14dee8008014a6f30a94167934f05894da60d9816ea6cf17cc31c8470a6cb0bb49c2535d85d6295a64ec01f1939495692a82b6a637040498d535985da271a5b8c4b509762dc29aac2e717194ca606c8146a63b0b3c4804e1d8b36387298dc0fb00594c2626184b514354c164db84c515d1115e22b927c97db036408149f59f464bba1ddc3bb1d8127c65f689f113e9477e98290c29a5b16a44094117891e34b2078c11701e1385e22884c71c2d40fe19c91129c2f385c6a4502d85de47527cfc4c90a212d462c5932895ef0b9c8ea4af581fe3e7c87e4aed80f613440b84ac195ee2bb417f8ac095db4c745a88af515e2164457687dc96af3e7c2384b4f8ca23f12560cb5116aa2d642c88ac126121f72560cac10bfe2d545ac903f169d2d4698d82ff169e4c6c2ff8b5512462d4424a8b5322260ce481e8b5696a34c7498d8b4f1246437c3bc872113922d548ef8b53205a13545a851df8bfe444c19c91df16ad44e626a9138a187193c861531da03a2d3a81fc0ff207e3c6a98dcb4f203a4c6a98bc5a50c092d3e57b8b4f262e0bfc5755317a62e186c3b8873f05fe3b845794b4f96aa2d3c98e861b0ee21cfc7708b56a63b123c491531b95820ba44db4af795ee0bfc5ad4aeb95d6123c487412f89a204ba98bc2ff15e14b2e9658ad525962cee17f8b3a83bb077411347758bee1dd2392c725095d475e39e86eb23ad40fe19c903ea61b114493e4bed897213145f649f1896e27c2576c9b709722bb2984c9c909722d4288ac4751eeb115422981e71edf07840164f6da7264c2459d4c058132028c0dd4bf1980a44545f84e6d82ea01041274e699cda3db41db83b51cd13db67b683bd1cd539b67368f7507723dba978d2f102e5495e7d48510911703fc78d90fd008e222a8d0cceb23413e7e07f85f124ad399e6758ede981f448c1418f9e8e9741143a54c0385da06741874bf78686252a21dcc0f17ee10ec7338c02a3bb47744ee82ef14c54c2617282e913b944562cb858b17e51eae31885d98686348c2eb85d90f564452867c5a1106d13d6260834309ea175c2ec87ab219d399e2108f869a47399c691412f80f64a5c0b98395025d1d1e3a38ee0a10f16449944747a10e1d1a979d12504a53c1e1cd8f06980f030c2204c058b26165c602443b97fa10ec60352f1a5e605d2977c353205d4afe07e92bea5d7167414943218c7a0c82944c4d31ca14186075932e8847108c8305285856a4bda76ac5fb0fa53ac6146937e9d073b547584e63824e04847414d8f9cc605546c7527f8b4e422a93dc5fd0b12169c742504da09a3b1a27ac59709e93fbe2cb85151fdd498e0bf81a88ff303fc3fc8e9ca4b712e4996525385ce0ba44d84ce5808e33924d9ca3905de26ca928c35b270d215e2b4835d0c4618ec31e88569e37133c23b45e38bc2178c69a480b8b26202a783d00f1acf359c9284e479c8e05440a78e9e9c8f00140a68e469d6f3c6c783814d1d6d3d662bc8f58a2e7018c8b950878db6421a7cccc6d09aa31ea791cf2309e63e6271bc05900be38da7d7cfaf0d59493e2bc810ea4770a0c1468abea45b17dc2fc8c52a443017402c805f1cb1392605880bb1c9148562638476a41f3e8c23a4cd385fe2d2a434ccd310d10cd619a92f0a21b17b4886443187f2171c218520b8a22064428343e387c633da7efc5fd1fbd08760e4825f0439481e2b49340a40b31fc64051e58cf60b1289dc40d07593e4e032913a9f0b025405184449eab3e4c7aa85791f09472e9688fe69e3f472c78f84eb2411472e27692088ad715ac7bd51b5a36a130c2608a08a33b0bbc529519ba08605b28c4c0c9088945f6260834323621e7a205c195081645d68cd9032a1ab0fb486a83e6a2d3498c559858f191512ae25586a8a2cb17dc2c8932c9c471644711510fa21e1dc28a5c4210ba1450e19392d0a283121c772513780324da24f9c48f092e27ca894c11f1b2144862d48589213d26d608880e881bf011c06f45ab936a16aa88dc05b094a0fec26f511982a202ba4dac2f705fe26d232ac3fd0ca901c61db8070a22711443db407187ea01c265dc5491975443e38b8ee4a21b03a48714ea39d464c447664c13891e304a885cc85091231724c1c9810b16260a87ccc450b163122874d17d17a143460d2819d13a142e6595858b1669) (q (ReplayFast.packedGroup 6 0x24ee17d899c91c30bec50889e711c217fc46f893b09864fbc6708589128d258649d8487127d23860f488e113ce17fc30b87710e7e444c474c339201e4e4a470c1e913ce28442ff87f116ae11444b088e105da23a484c858b233e260a474c4b123c22602470c8e9092223824b0c5ff0c2e1dc42fa8ca11692298c1768ce1270a2582531cca1169223a447184bd14c52d5e46f893f128212fc2c58a638bfe4fbc67049e785f6279c53187f093cf0bec0f4899d8fe2125c9fd85ff14222d5c4ce86170ee21cfc2fa89e7270a444c6508339201e2ea24f3c99d0c2e1dc439f82e922260ce48078b44933b26744f34b578fe212542478b5705f62ed25abc2fb0fe2125424b8a110bfe2e6465091db174e16349f68ce09693162c2c6896294230bec3f88b490c2628f49fa90df0eee1c0c1bc8a11248e251a5a4c6130fe228f4531c48f255528f626780ff16ad27b62c687dc93cb21e45cc499da07e40f23f8c7f1133a432a4cfc94505e624c24cec2fb0fe20bfc5a447f18fe22674486899f123926764ce87f10c260b5c4f2829b13da28f41418f5a947b292c1468e1524f6291c2b29415147927b69458aca93cb26743f88a3b27122b924cec1e9133a1fc485c89e5133e2caa4f2c5172365267e1468e1e933b1fc494581e915bd1fc63f8940f05f6505c4a347f185f627b42c494111f7617fc30a8771281e1fc44e3899d1d324f6a3f8c5ff0c2a1ddc381861305ae267ca0c924728264e243f893ca933b4e244ce499f853616242ff86150ef61bd43bb87030ee217d40df9247179e267c9c48a62933f267c4ce89e5084e40125e7d405179e15947ae8f19050e067c5354bcf979e4e045375405933a27a414385651eb927b617d89eca68f147c77548b3916634043ef49eda822503c3988fbb0bfe27b4539940517a64d1c30982d7283250345d05419898e21e2a0bd38911ed50560298ddca8230bec7dd85ff0c2a1ddc381861305ae503c14d8cd3248e5044a0993890c260b5c3f8837d244d504e14d857314de0a1c7ae541186f23d6c1438a6ea81f07a47dd540d80a637a2a05c61305ae1fe2a04c5731ef51fe63fc87cf06ae489a7ddcacb0bfe3eea28dc1f70a35298e5358a63033e370e0298dc2a80f364c74481d899cb03fc67287f8a80b12fc8585403983212f46244d23970a348c5b04a738b1e1624539540194ce2ef45dc8221167d4ffe17282eb14a14ff653282e71679468e75e8e0502463c828cec58f2701305e60b89fca2c746748d19163179932c60558cb086c717c41b151cb8a3e472a9fdc613158113d624384f4886302f42184eb581563ad27efc5891fbd3a763e78e9c9cfb193c73e4a7b8f9e29ea2f1c5690bc54b6e31c92daa77314849dc4e3780b638da916c5f5245912a625984a8874316441d04bef89762fba8c5c589231532c601c8cb0997b167465e40f5807603d2693c1271a4d4eae05c93aa805f05fc017533b8b2e4cea99fc591267d1a160938684a17342e42c88589165143a66b9858b233a468c8b190e8a33b279c47581a514452a561778a94939b2734174919c939b273417389a2a7f34fe417782e713ad26661748998a7f3297417489aca7ef0bac17288f4a7eb4fd4247848b126d4fd649d8497172d4fce9f98a6705ce2cfa9f9c2eb05ca294a9f7d3ef05da0b9446e53f191be0bbc47b4d9b9b3627929f7c8df05d224829f6c9e505d22d0a9f5d3eb14e20b9c5a453eb85d60b9452e53e9a7d229c417789eaa7d30bac17689aca7cf4f9c5a482e913d54f9e17682e513ad4eee1be92bca4fb046408551bba1be421c3bb495d86820cfc4ae4ea183ce46ea43ac8750f6d17762288d491d4203ec93e445d8bea145c81e845d0bb92c3e9dd8b0e930b2c9417f8b8092fb25f42598984a68f251c5de934713d94f965e493e396360bcc5bb53e182323b7a9efd2c524f94f7625984bf143547c68f884c3096a26f28f8cb05097226ea8e8d1d123e10d8e153931b06c64af239dcf0b1d7a3c8439d8e04a7b70bec8e153d995364f648e8821916e14f668f88219279b2d9c2598b68a793492c62251f1a3e231223e2c5a90f89258625f8960a3df47bc50e84b7140947be25c84c5184543f68f793cd098a30a243ac35f069e4c6c7d190fc88ef12c443a846f08ee114c98d4a8b836e132c97b80d902e104be19c812e940f281c1778a8a93a74f244e982ef14b14f2617382e9135127669e489d305da2d12481c90305ce24b24d7d3d913b20b9c4d753d985d20bbc52f53c985ca0ba44f34981930212fc47553b3896a4eca9ddc2ff16d93a7607f8e9d03da4f22039c4cf01fe2bd487e92150c9e06dc97b85e9277619040398750a7af23346bb88bc8543092c1504d3586ba11cc69a852126354f0e587848f12390dd61ba92bca7834f0c26293c0a73f4f5c24384951225305e25989fe93ab275460b939ea3b3476450984c11409476626184c51831474e8ec91d289f3067c27c539385f625028e9cc1b098a285260ad1d3182a12dc61e4fed9fda4e4a9ebc917091e2c1a855c44b215528465dc848f1285275660b8a10935727544d582e914b5275617782e713a94f569ea89ab05d627a29eac2ed05de29ba9accb21090e2c2a5a3cb4726b14f4e1738b42a7a30d7c1a792bc820f041c48652bfa57e4af415b53cfa79e12fc2628afca3870bfc59f4815902a) (ReplayFast.packedGroup 6 0x16d43a78ded03720ad46a482af074e0b3c7a1911720ae3b544b3c9671bb5380e15a874f1a920d9c2da82d5059e380c75bcddb1581380e3a78ded0372415a322cf691e163d5c75e91191cf516d63a78ded037246dc15a8e8303d237dc8a486450d8616d42bd92dd02a202bc1094df79d0607940f682af074e3d0c6fb4e01a0f2123424b8a169bdb37b43a74b2f891a125c62d8c53267e3172577cb2f1eaa0e245774d8f9b1e3aaa606ceb715f70e246c4474f855e0e9c16a82cf1c02380c4b6866d1ee62bec7fd874f206e3de40f681e51e86303476a4f7992da3aa27b9c2d51c0625b470082b5059e3aa40f681e9087a3d7c606c96718193d7e8d189589eb307947a1c51f1bf93aa621e843a9c070ad47a18ffb1c063aa46aa83570701380e7a18ffb08a20ad4157860d06fa3bb49a38e029e870ad418f863d1a8d3b562dd8bff1ed638241048f429da30ad46aa4ea9856a3aa40f3876b8ed63552754d2771aa9380615783a705aa3a0c0f681e50a663aa44b6866d1c013aa674181ed0a7614cc0f282b5055e0e9c16a920f0c723bac2b94e8385aa15d2701c47326ce011c9b1443b86ce10ea700c5731bfb460422b802c9bef0b542b94de786fe379a6f6c64f063d376e6068ddb07120e147004ddb9bee0e2c7c44a7994f2376a6f3c277014d376e54c848d12113756014836c8877303421d4dd389a222dc18a8fe092b3252c4ac895b12a2404c47c443ba7f610ea6cdc403088910ee21e843a9acf133c2688366979f2f3c57d81fe99e74c446d94ce39b660aec6e949c1a212270261ec1df063530367c78e05070e3e5a605cf9d17ff302c6064a3da57a28f25f9c46d06a6423c98d48eb94ee2b02437d10910dd239679881211d9d236e47788eb11e2236c47285ff17fd2f7e7908e05023a3b7a5e7ccf3063d2e9e022836c96af2d5c1048e8296af3aa408c8ed0921f248c17f890e9693010c0e985f31e8e14840f74b3b8a762c7a405cb3b0412202a59dcf451eb23d7a597c9951326255c4b889890bf62ffa590c2d50c552c7e93a836c87e30fc46bd4b13a1c20c6a585c5791f392bf6014801f02052bee04b80a1037923d617488f495f3100c8c44af59ace3b82579c0b303552bc66eb8df90af237ba577cdfd1bb615e47044aeb880a142a574d1ed00290e9e16783a695ab03246714a838b46478c1f44a779ef237ac1c38f7294c73e747b485c71f2d1f9e05280991ff61f9a292c5ef0a4a149c51ed31b056d220626180ed068246c44404a1584322a62508c4c3096a28824ffc06100ce0fa24f8c5f71c0527b615b80431fc5279e2ac82c893cb0bfc59b49e18ada3dfa4e0ce6917e526fe59b82ff172526ee7fd918e9373445c958472d8e5a204a4dbc4c7268a0e3c66249a7988212e450a499fa7664a324cec4bd096e131450c49839346131453f49819302131425b89a49303268425c8a8091c7238c5d284b913bd25864f084b91765257e9848c3d0972283a4a0c4b9096e27fa1e7c81d1b2607640e89197079d24ee4b08495091e2ed248ccafb137212dc4de4913937e12e45894911a38e2c22486d403098212ec61448f380ca108e030909486770cec21148e9890e4b92097cee508c603ac09747f189861fc2471c4c5096e278a470d3f3090e0bce17982e526b9237e9e4924b096a317a462cc5f0972288a405cde71bda15e46ea47f1896a278a3e9c5a91015127e9dc8fc885e74f4c53541078fe2041c179891b092e123c24a8af3161a2c8c65084c722260de4580887906722cbc8d68b2885e7041c4cf81070fe2123c17987f1092a125c17d8107173e2f446508379098e444c5d68bdf10f20ce424f42f397760bcc5b5449fa35a2f62083c7f1020e127c3e98fe91232244c46288df11c61f7246fc4b51229231648682eb03d223ca3e9c107093e24343e98263122216344c088db05da3b523e9c107093e243448c898111b60bb42fd858b19c212e448a449f820e1fc4247849f0fa62b6447189bb05da47c43ee47d3893e1fc424a8497020e1f4c462826311be131c43c89b7260a2ba417689ec91bf098c4df8aef279e2bf4176858d11bd231656a941915b91f4e24f87f1092a125c08387d3118a444c19c88e125362bc2470d113067217d465085fb0c2e40f43b889c126ca2bfa462cb1f137e2bbc462858b05da12c446fcce10bfa0de459047d395aa2b7456f911319420de419c8ad7256a3c1c56d449f8fe2123c24b81070fa6260457588df11c2127c471c5892785127e86f87730bea1f7424f8b0b23222be49818b04893f437c3b7878f0ee241148de91cd093e46aa470c2eb03d228fa46fc10721be1dc439f8ee11611231658f8aef0b160de466288c516411f4e56a8ad9226a17ec19c835d207a2b7a083c2fb020e0bec3f8848f23860bec47488e3127623842ff88f711be4fc42c782630fa624e2474d40b11c724ec47085ff1282185c3b8873f08a2407447188e9205d238e4af85ff2372238c84c495f85da0bac46c48e38c2e1dcc3b885f511c64e1425c895e91c7239c98188e29303184c51e4941927649e44a0493b91c217fc3f88613092e125449d898105e6260c263826310f229dc57a91dd13e233824c1c26315062d4c1ae8879226a12c484c82ed05d6269a4c0c93b0fe2125424b88e10bfe260426388791675260653589e50b1e12c42678d9b19c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0c85d436386fa0d8a188c31104650d8e29283631dd50d5e0e98b49275217cc7a385a1066e0f9a188c5a1211d007603887c1003a1844152934d265e10f40388cd506220d5c96893b713da3f9a1abc071087a0074997934d0622184415293b713da279a188c2a50c22335422888b101f6074c7a385231d02019403391370aea156c6ed886e854f0b140ef8318803b01c43e0801d062201c42b981ad92da3dea00ec31100e2007415b82a9054e06b200ec01d06ae147c02182b303ca07a483e8dfc86af0994188c43d00e20c442b98357056e1e941548365158209d453b43578622007408080fb074e07a483e8d1b0ae607a483e84511f920d5c80443a7803a04049c180fb062215cc038843d083a0d5412081e11d020c9c1bd8fd91bb627021aac4a1074d0c46038801d06220adc1548355079607a483e836487970adc21e8ac114ee011c89b92c486ab0adc2ba81e903da41f49dd431180e210f408080fb05664c349a391370aea23aa00ec071003a034e2b989b8803b01c400e82b7054e0aa406981ad92da06b41be81e903da08cc016401d81a601c41888573003a080c95843118c1a034c4b681ad0a3e010c9db40d380e2034c7fd831881a701c418882b7054e034c0f481e706aa15d451e837d1371034e03882b7055208cc069857306ca0e9e9c5838086cb3f243d9863f25d9034e03882b7055210f4069837d04ea3f2447540d388a215d429d80d308e90c4615980fb020201c418881e90aea0d5498689b886ab0194049809b214e06f490f431181f604042288233261a2d242b985e107020c9c804938a84eb011c962424f89461db2038d05500e1022e80e896d0cd901c6038808b049e0a4c13a831086270ac46b542758c9e06dc26885110a160f7c2718274862301c4861824e84eb2a2c8198e8e849f022c03883a705aa0b3c12790a9062a0c4c13a836106aa0d944b692bd03ca14ec7a1874e84eb167426882af056a07b40f2816f1e8633ac1ec424f811601c426882d5059e15d412783110626330c9648ac1094246246ed83e5218203fc07e875c849f093c0458071203a0ad46e9891c849f0b5404580710aea0b3c89a896d1c0a3da415a824f1582376c1f08403231e4302127c2b51ba613447e2831526e60a14967408b80e2022c188831307960b541d3807104ea022c12783e3087a0c4480e896d03da14ec4b381e91ebd0f8e21e80f701fe03f4158930112da115c2b989670b76302a127c2d5074e01c4045831104ea0ad41f1863f02ea4dcc12743e3855e07b40f282a11e86466c1ecc573239614fa13ac08b062201c413a8d6706ce330c07f8e6c87a3006c819427580e2022c13a831106260f2e26585110a160324202844084eb01c489a82d5059e09964b681ad8aea3aa2045c071218606b40458071074e0b5416782af03da079429d85351bfa445c80e896d252506e675e93e11c0906b603890c3056a01c40458e9d074e0b54167896d087a0abc0f681e503d23d0c2b98ddb12b23d7c11381b31d7a381404081191cce1912045c07105aa0b3c80e808b1cfa25b4741843a811701c4861843c80e3415404583a71bee06e40d68071093e0d940f282a90b6901c604581b9035a0f2c13a8df706260c4416a82cf1f3e0f4411585a1052e3f8465183e312da43847cb8f211c0a39ec7a08f951c9205f4024803104ca01c21e8c1ad03720ad40238ec3163d0f2e1e983d084eb0f6c1ec41ad837237dc04581ad27724e1c844851f1ffe332c1f441ad837237dc045831306220b5416781ad1f661684651896d1f1e3c8470280b3009200d475b83111e4205f414b822b0766190c1ef840707e639ec8bf8f9c835b37dc16a82cf1d6e232404582cf01921cec04581b90796032415a88c9059e43848448df706220b5418485c3158235541d9876b09ce051c13a8ebd1b6239ec0d68f208ed7101c4b68db11dbe3d041cc82bb12351cee893811487bf0f841ef8cc287970f341e58cc287333e545858f568373022c1d381b907320abc0f681e50b6b07a47a1832709420e021ccc1b91bee022c18883a7059e0abc15a81ed03ca3d0c1cc8ddb0b6a1424487939b09c23f645ff873b1d7e049c70445b59bee0e646ed81b9056a35540f4808b06220b544b68f5e873306e40f48ad5011506e615a81b906ce011c3b54275981a38020dccdf705aa0b3c75b8d2f011716d414585b503720ad416a82cf01160c5413a81e51aa64bac4b68bcf252509d604583150b6a06e415a82af074e0b541678399039e40dc9a8911704ea2f3c052860d15820df46a48fb311920a140719325007e34541f484150c8a2cbc577439985aa022c18a85b503720ad415782cf1d862b0441f88db05263ecc46483991bb624760238b1e873308c40d883db09fe0f340a0839907123cf41048f6491b73fec4dd8ddb008e327c1938ff8907f0ad476182d5062a0b3c6d18e0512da3ecc4648a79046236cc671811b123a246c9c4891e873338147b48f411f2a3e6c76f8f0b016a0fec1cc408b8b6a06e415a82af074e0b54167808b03da07946a992eb1e8625b43a7d1172525047608e8ea281170b5418f864f0b6a06e415a82cf1d8625b45608e051d7a3c8409188db029a3c2c9499151222e022c0a0411d8246047474545b5a0aa37da0dcc2b50e9e35242da8e03037218dc2f3883f002906e670181e503da) (ReplayFast.packedGroup 6 0x1afc16e92188aff411435f85f90ba6316c24f857e938303fc2678a7b11924bc44e0809520664da24e0c03f010126ee7708ace93734a2c62a42a1807e0a824d9c4951d9526c65c3888d17190b7616e8fbe934f31242108c188ec742c43b18ce09347123c4954999a74e125450644f98842125427c474b87361d2a4c8c9b305ce26624b3c28714e925864b08a21096e28224b0c4c50972309a1bac1ed06e925662f7910c927f2ca45868b2309ea2c02414cd2316d51d2e414874b248d246e2cb8c1a91d70d0c7f748db83ce078451e48cf850e3a12462d3dd1189075e14381d68a674bc42999224907f20fc4f782e9169917862ca85e090e3454c2c5916a90df316c2618a3487df39041f7486ba4b21a7a29cc539132d06b60d68c388aa3154464548639c863604002483f85da0b944ed437787260ddc221480b807a040a3fcc10113ea4c6a3f8c599134116d607d8101005a1d5c2da47e7a66221fa3ecc5d706c91f0617b8b6c8f670bdc529476d934e130c25a8a1e8e9f1d3c26184b9151d1dae3b585910b32297a3b5ca590b2a2e1a3b1c5fd0bfe4d62299c0410a651d3e4d184b513491cee5a184bb167d1c769268c63096a312a364d39926850f661ec86c9034a28a221dc5970b3229921efc3df087629d2384c5f726ed10ee1ef843a8d9325241ec89ee8caf23c425f89868c8b0bdc17d8ad08c570d0c6ae879e8bc30bac3b145dd932a16a44cb43a7874e23c208ec11d19e6368a287c5250a1d17664a68bf712a5170e90581bb0a2116d608093328ad715ac17f82fb167915ae56182f715ad15465c482191565150e8d283ee8a6714cc97845398b5a2642299c081012a40ca292c2e705d62d32287ca6105ca29d227ec5150a8621b429742c988ea12ec9028c7f0591127e62d8a1516dd11d662b918288bf1a84384871d0df2117a22bd3ff27f910ee17689b0880f284462184b9142d10163f8896087e34aac17b82fb15890d561aa8c5a87c7200410c884487bf0bbc17589ee87b3067c0ce8bd487973e8c43a43a7930e06844a4437b897e307a1b2c5f7234d0d5e49e84d5127d0d561a18c3686232afc1778a36859316b463e429d9856121c60d4265a1f6130c25a88e6846717dc2fc8c508367442c4cb41b198a23b9463541ad868631720a4c63d062e05c2045cb9505fe2ce2038c2ef05ce237200ec071003a35040a4801d00e206b404586c9265e06c431a80f70c220a949a681b30ac630f416241b38ade06cc0f0837d1fe63bb20d9c4a127163bb20d8c635063506b60a48611003a01c448082a5269a06b40f48c9f0366019c049809f252e190c3e0896d0aea376c0d841b382920a94308801d00e206b466a824e835b00740a4932f01ee18440388901035a4eb404e809f0b8206cc32686568367024c04f844500ce41f430882a512da0c4429985731142155423d82c8836321cc438886310d621945f585d8835b052400e8071120240940d64149803a01c46a081b103d205220d8c071003a06c4045862b1f8e0524127837d0add06c60a481e900e21f040a4801d036200640128093013e1f3c321857515820db46ed41b180e200740a4824f036206cc119424f83c2079c95f41b3803a06cc0a4802b0052007c127881d280e190c0528228849f099426780ff1fa508ce03883188363052400e824f0c7a0c5c11981b104ca01ec0f081e725d1093e9648265049a335a0d8c37d003a01c40d88233899e03fc86e414980e21f04119801d00e20524913801d00e21fe44b6837d2811077e99f89708293052403887c1035906c64b6856a829300740388ce4803b415400e864f00e20c6c0a48611054a007432780710362195c8898fb303d23a820d8c611054a4d3499793b713da0b242ac81de829300743278071049205240f48b130aea4ac4038801d049205240f485750c9e079c7d9824d0fb20c74038824909fa259c5604149803a193c038831b0466052403882b70bde00746a490e10c9e092418e80c503620a74127826f06aa4bac0f68ad5277615cc2a88967121d0d5630283548293128402182b304660074038835725d63d640a4853d0fb2401a0a4d1130292040a1abd3a30bba0d5200ec071073e0072069c6390c6e005477383f0803b01c43e080d30c220a94038801d054f27b4163401d81a60d940f0801d0b421844152932f00e2114426688b101f62fcc97e852506ae26ec153436581a64d34997801d00e21844152836506c627b48e593b686cb114407d81d3169221ec0f74363854a4e8a188c06514c60e6446742a9a4a636144ed427590161ff2069c07106ca034c00e8365062201c41bf837d06c60adc15482751f9215d4560837b1bb50c460328061046614e4188436386c601c402182b31eb206b62ba81ac86f7463c18c436586c600740388af907960d9415b9089055209d41f4832f1f920dea1b2c01d06c62be41e58365083a422402183a707d10f2e00c806100ce08cc1f481e90eb90e9e193875d070207a4250436586c60074038860d06fe4624844804305660d940f48c9f00210d96159860d06c90dee2ba8eb686cb4e8c1598fcb169217cc06b91ca86c7007403884cd06220d8c2b98365056e09d47d3436586c61074266810101f6127c1b283811d02332c04c81e121aa18ec3f34365899a0d4c9c5837b06ca143c03a864286cb0f9c1f4863b0b42)) (q (ReplayFast.packedGroup 6 0x391c7748e471c723a5a4c2d2b7005a21a48a485448a43148430892b715d600b24b7c4d520363b924a7c94f1af925960c692e2929f406477247c98c221f224a0cad7276915161568544927f182c325862489530ce425448fb8b2a16b447d490d8b2a23ee83d923091eb29cc538859517c923662b6896705362362475c97500a62ff246cc5bb19263daa457c4c526e122b62fb9314905f364c0ec8339072a20ba414c2a5013e182c34684510c5218d431e85f319763312103ce1b040e462a22fc5f708bd150e2a1843c8f930ab496047ab9a26119a3bec5f7098223aa398cc9906d611ca2f8c41510690dee4ce837a80e301c447a88d88923124425992011942253a1bdcbd512820dea18ad20d0629151622c89b48a5b01940308252854f183c15282a689eb07848148afd0e3d10de88882c4874317c443440f981f24daa18ec36d174e497218bc1df020d0c565d984b31769077e08b831703be0a7621b801c83bf045c80e8315063a0a742fd90df1f7a1dc428b873f053a14c427a83a11892269c24a81de8743121c1a18c28863b14ac18a861b0ee21cfc770893f0bf61f2218bc315022e0c5c26581b726e6193c18e82b525ee020415091f8862f0c5408b83171382184c29591b90a5a23f44b988170bf61df4173890d19c10c5e08b83150a5646e48d985d70a2e270430d87710a5646e427a890d105233842a28af70f562a2218ac1170742007439888ad062a0c5c40e81e103ce019495f834d1ffe4a5a456d05525911cc603d84d1003a22dc0b88063056a0dcc127460580f6168400e864f1f6606dc96d81c48743045c00e9291022e00741d0860506b244d2302d39f05fe205a1d0c01d194214ac8f490df0ee21cfc1d085fb161e261425d8bef277e18147708af71721181617f8a5e87430e8429591e90c26437c3bb83030bf61cc446782870c091cc694590c88a8b294c9c48b0d05fe2daa1d0c52b23d2437c3bb87030ee21cfc2fd88fb074226145f793bf0a8a1cc44d845458a2a15121d0d0df0ee21cfc47d85fb0a5647a43bb865d0e060ecc00e8383074246544b28e85115a0a1c4dd8a49148e0b647ef48ad9c4a4a2c48943a189760b2425a87951d0a17241d083f70316096c05e88ad115e137a4b2c5ad0b52244e5c582e7156923ee57789b8894312847ec452d8c26304c29648179366268c5b4477da1be1ddc32e8771208a17ec99b46f7826a3f5208bc117020d0c061ac864f1f6a1eda08bcfe9022e1bdc40b8301003a0bfc86f87770e062e44713837917150c0629583010efa0ba45674301803a437c3b885fb0c9e3ecc7da8301206223ec09a893122f62daa47dcc7316ea30fc2619164902f270c17f89d68efb2c8c85c84bf0fb91bde86f87710e7e3b8440b43a18bf640f486f87770cba1dc482285a924e648ac2e483a1017a0fdc37b877c902f205c86448ed9942007240bc5fb24e223b486f8771205a12e4177881705fe2c62302cfbd0b4b082c2d285130c0923b62fd88271fd20bfc4e14827a4e2275a40bd0df0ee217ec40b84b923aa1f742c58a5c902f49c45ba45ff922612fc2ff4809901212cc25c8a269013318c25f8a1e8bff12cc4de44f9a2823f540a68d7c822f17fc317852b09f2045c2fb85fb21be3ef43b8851715a117fe2958117101217fc3ec48098a56440a2ffd16f21f913e62cb81170bf6437c86287790a2e1c8487e85ff1aa22dfc49884f9172117fe86f87770cba17ec5128a3311da204c21084950c8e402a08bc107003a17fc40b81e103ce045c1e5880905fe209a08bc5ff220617ec7de85db0a2e3064502811712c9205e40b84c72372437c3b8873f0a620ce43db85e9250d205e2ff91b9237e17ec7de85130bb625bc5038991102e0bbc53f811711f5205e8dc90df0ee21cfc29885fb0c26205c8754991950e0bbc501496fa372184c2fd8fbd0a2646fc3ec91d31306275440bca09050e2c2a2ffc107102e17fc2cb90c50c2e145c3b8873f0a620ce41a191ef0fb2444c50982e916d5258e54a8a12902f00742cb89190fb226440f081e70b2e17ec86f90c50ee2145c39f88170a620f2c1a18b0c839b15f40e6909292bb443c30d44678686119a14ec5970b220a724a9c96312de0cf44a945d992ba17624c1c9830982130c4d04bd5933a305a4a0c4b31281114e22992ee8bc7178c42b4bcf8b124c9a5c6c5912679045e26181168e4b12e43924185830a446a445ca7b11152db62698f1e96930a1c70e47c985fe20a221bc7c91cfa394421b84e323bd2cfe23a8db689eb320461a84f518b12cbe17f8b2a963f45ec4c547d98fb23382589c28722952c2e88285a50c0b07c43024b01868614c257cc33919892bbe8918a53947e0bfc5294aeb82220b1a56bc5950b26299256acaeb0a212b4687e8a05265a2d82561c59b18492b060fd82cc951f16249154a8b88f64a624d5d32b13552a0e7888d2c94f312f47e744e989d217221e3c4c5078d298e083837900391cc61738ab68a8b0bfc2a28b8c8ca74f549f4932b0e61151628d86530a89108e03292030c7e108a51ec09b00c64cbc0308093254128563ab89e686df1d5c1b746bda75e32fa10ec6bd043928464bf839b12d1050e0a18ced0905259e91d8be92476259a506cc3118da0e6c6454239850e08e2504c595119d27d68eb8ee093cf074c66e45d399d2486a16ec727208a) (ReplayFast.packedGroup 6 0xbc12e90ad00e902d6094804902fa4eac05a42739e6237340878e4d017e3c34094806d1e5e13cc0608f29158a251c33486e30861043e6e6802f021e053e23f88e4821f053c0498099005e025c0878f0d20b23ca46e68ac50e76421212bc3f51e59053e017806d1e5e0ecc1db83bd1e5a4d24795410f9b9a00c4798802f158a01b479790d70cc642340878f2b029e0ecc1db804a829f02a404a8fc1029e01ba087cdcd1e6200c456290d70cc642340368f2f012a0ef464d8fc1029d01d623f8ece80974d24796402f80da3cbc799802f09d63cc2017cf33005e012c796832f021e39340608f2904ba095c79b8f25227601d4139410f84f619bc33a86650dc610c479480c5021e373213dcf33005e37340258f2d04f63ca4062834884f70cbc12e8f3722760ecc13d87328693012c796806d1e5e0fdc56280a9021e19a437192d4821f3c340188ac50691012e0368f2f07ee2b1402587130e22199437d8cd1021e3ca406080c51c9a3c346e680310693435c798410f84ba095c13c8dcd25623cdc562806d1e5e0b2c7958035076a0c9408789f50691012e562806d1e5e02a421583b7076a393479580c11e52097421a402f9e66012c72680c1017e3ca42188dcd1e1a01b47978ac501520c5402487130e1e1994017800100a910c6562806d1e5e10c42a3cf370a8e3cd2025c06d1e5e3ccc1fb8ac5015201645c58ecf009606245ac4b8b80b201b47978f3307ee02a404c809701262e2c78693bd1b9a3ca40248177171d10d621a8f36971f2b140368f2f01521c3c2158431255e0ef479b82cb1e551cee115822f0e752e2e799817f00b201b479783f7158a02a45648b598e021c3c2158ad987660edc1ff4ac980923732562c06d15373cbc467cf3111970e2c6e6414f829e3a9a1ffd0011e59050e1c38dcc80db02a406480c31c9a373401881431e6e0ffc03680550e8e3c4a2a3c099012e151a41ad0e71e491d1e1c48f2b086b0b2c79a406d8cc642346e680c71e1a030c72680c91e52025c0368ea702aa33c475a84348e770894792406d8cc642340a18f371b9a030c7268031018e3c340648f29015202540a7873b00d9053e0a5814f0d5a3bba38ed085045608bc38e473b9d6a08ac38ec2731e490ffe6e680c71e1a0c560948f3082873cc40a18f2b01923ca412e8dcd0092030c726803100b2031c78680a90712435c33083151e660ffc0bf8700862b030c72680c71e1a050c7958dcd00620e2418a90d6886b3c941158224862b19840648f291b9a01240618e4d00b2031c78693ab012a025c04983fd1e5a400421a8ffc82870e3404c83271ff20324794825d1b9a030c7268059018e3c346958f310252050c23f8ecf062a0ff42f8cfcd1e590c561938093215a032c50488ca828737340638f0d1e6204a40648f2904ba01240618e4d00b202a404a8f3309da0ffc0bf878d0296053c0a18eee852317dc2c886a4816b1c3c35980b509e606ac14690ee840f145c03d8835082a081a0fac1f505221cea0fac1f50e8e0bdc0fa829115b107d614885f104560a6c2f88291062a0a0c38e822b23a24f6454788cf03e9237e1688f5c919f182c15282d123ca3d1241bc25b0b951d1e56284bb15910a4661d85f1052216748e8871d11be2d64164c2870e8d0a4600e8c3b0be2473c316883711be464414881f50bf61c7416488ce852319342b48290906f12c45c581f505aa0e7c41b45f18be22a6c0f481f51716237a274c62d0b5213a48ff4b718b763dfa2f8ca9b16e217c43cdc2d50f3600722f8cc3b16e2473c25890cf03d2237c03d85a1002a0e548e8851709621c7416485f123152dc65b8831497171c748dd91d096e30bdc5ac4add8572041a56ccad909762b7239dc2ff05f61cea5adc19125c52d665b893cc96670b441cf4b238c0e188a587d19320652c3626780ff222927865c789e105ee2f8a585d2a90c812a260cf8a8895ef17dc5a44ab9a492105473e49e193c22ccc17f8b8e93c3324c167843719222e3c4f08ab9043216ec7a749e183d216ec4f04437854a0b3c308843695df02cc3c64aeb9e7e3d9c1048dfe8bdf17b42f780e895af01746524ad1803a041a1dfc631077d2a5e2ca9230952b2a5417b8b58952b00745d049a38c0e268a544c489129d2a1e168824894ff1d7c9114a6d8b3248c24d0c9a117b60a1c5364a7385062a8a0f5cba305ee2d6a0f1c1eb03c600b23bfc2ff126910b61da842d064a3492299c63b0efd115626792811e36115429943ed80c2019c1f6411f823e04846e54a5388f23fd2435c59110d5292632e8a2694670bbc4864a278bf247021e0c5f70b361cfc36a86bf1d820f0411f4a2585ca1a8250fc909043224d2504c47d08f2074a503d13726ae208410049f787ea0ed410f4947806a01549ba80b31e1d23de4a389f711ed280e6d88e7f140637240928da6940739fc8948d9493ef0a34141890693ab2754146828714cd275654b82831779251e1438283128d0936126829a93870f8428849c1814a456a4b2c17512ca05ca4ddd2e3014243d24dcc1b90236049c6d949b58c963eca4d9c01b1ba926c66c785aa90c316747d8473993ee067c0ce8b9886431ce4190484590c20bdc42243e387c6234a4d3c06700ca44244694521a052010c0f285210ec1094e0b482529347158c31249a185064082341c5bb0d0526769be89969323))) (q (q (ReplayFast.packedGroup 6 0x114273806d000602a433386b91e2a3934030803d23ce01fc081845311b504360728eef00da3b1c7fb86671b9a001c7958031008a01b40018d2b26ea41bc7978e4d0a0a479c7d9807e81cb339c0728f3303123cc40038f2b008a139c0368f0d1b9a00d4054814f0cc2199c83686b9021a2bcc15c8309020d039601890e4815300d486b40079b9a05e40188045000e3cbc1c6824904de11ac072936d015103961c6840300061102003c0071c9a05e456c80b580da3cc41c5906f0cd21b8c33386b9015600c402284e708560fdc1fc83f51e663cdc796914f00ce1c747778f291e2a02d478640079e6200c4036800323ce01fc81183d507663cbc79683f51b9a02dc1c580e50e261c443328cd100aa001c844824507464ac4165827482f301b406580d701b23b3c777818102f2393484b86970dc63734072c03120463cbc001807f1e62011427380b7071603920bcc0d71d9e0364777832700da05e41c18dcd209a41ba0bcc0d71d9e0364777818101ba036c0658f3100da34ac84b8ff70cce3734837838b00733cbc79a84031fe900c601c8f2b006239340b48f0d02ce3bbc0bc80450296139c0368dcd006a02cc0d486b70cca015410fc3891e6100e60188e4d000600e409dc3dd027500e66e680311c9a05a478681671dde05e402284e700da052c79780bb03521aec37184cb000634ac01c87511b06039415092b1071e32da072c3b307aa095c2154039843e3cba018c0450296139c01c8f2b1b9a039478680311e5e087c025c0ab00da41bc02586671e661ae4931403181ca3c346e680391e560114798814b000600c409dc38d20ad00c601880ab1a560ecc1ed806f09f619c479986b9263103966e6803100723cac0a5804500da058c777813b1d9e128c13d8f2f01ca2a6c08783b3076e097213dc0ab0092139c03684ff1f9a3ccc7968185094a09543d784031a2d04ee036818104f613fc7998ec70d1e419409d84a50be109ee068818100da325c7978dcd00da1984837821f87163cc201cc0391e61072e20190da8073052c6e6803900da0e240878cb107660ffa087d06f015632ba022cf35021e0e4402241c184aa029a0c7cdcd00da41bc95890891c99012e05d806d006241bc331908d00de35641d9804a821f043c795804502f70e3c79a410f9e623cbc036810f1e6613ac1fb817b1e1a37349ba8d330cd2052c37182f9043d05ee001827b1e5e05ec767806d1d8e3fdc33393751b9905ee001818f02f5043e001810f1e1a0644797817b9b9a07040de410f80ea37340bd8f2f1e6213cc05d8045070601b4001803526ea043c333866906121ae43718e0b02960be410f843307f20a3479b81cb1e510be600183b3077a01fc72641c180da052c0b481c084f73bbc0b1841283831d0c72640a98aea3cd2022cf31015225b413d86131e620114795806d00061a343268fdd1e5e0e146e693750cc2199c83686cf093613cc23f8f0d1d9e064476381c102c63bba13dc6130d1a18ec31e864d1b9a3ccc79880451e5601b40018d2b006a0e240a78f0d04f613ac79785431f0a00f40b483ae84f701b479880451e560e244a8414f89da35bc86b4045808a02a4695875d064e0da41d9814f1dde09ec137802701b6035c76782f90a3e460217cc32700da10741c092d10f0e3cb405283f31e663b1c252868f19a20e9411487fc84df3c9c022826f0eb909ee0548045064e0da43ae84d1271e02a4022875d064e489a139c7fd12ad053e054814e84df0c9c7e4414f808a1d7403180d9064e489c0228102815301b40548f2f1e62053c465895101523cbc6e68f3104de3b3c465806d000613cc2758f0d1e6606441398eef1d8e3fdc333906f1c9a05a40de426f9e6202a479788cb1e6202a4797814f08fe3ccc275826e84e7058c872426f80da25420a7cf350152053a12ec3ab1e59053e65083831e5e116c0368003071e37347959135006a4dd4800807f0cc63cb473486cd029d05ae9ba83b5064a3a9433140a9800602a421f825d04de3cb41c18f2b064a116c0368cc502d6393401c83b9068e1b84334906f1b9909be05480030802110a12ec0a900063eda0a7c325068d02a600180a906b2366a054c451205d01b603688e51b9901b60548f0d031e053c828806c836709bc20685c480db3a9c0368dcc829f1f240548f0d031e0a943a440e59a560cac19688a0818325cc0d940b587f20fdc79b92ff1e6502a618a8dcc812f0ef4706406d824e3cc2017c3bd21e6326a001c02f000601b479780971e5602a46e693750cc2199c83686b908fe3cc47678ec71dde4b640c380e51d4e02d46738f0c816b13cc2bb814b229d02a60a78dcc812f01b4797809707f210d204bc099012e024c05a8e4d01823c3482c8f2904b63cc4054818700e902a66e6804900b2000c56280a90e021984837812705663a9a060cdcd02fa02d47268059158a01b479780a9009200c479884f30252043c86b86610cce41b438086b905f23c542bb90691dde052c6768ece816b2b140368f2f0152030405f8dcd1e523c34186817d1e62043c00080b4821f13cc09484a721ad000e562806d1e5e02a40178f311b9a043c72680c1017e3ca478684f3025209cc795825d0006435c333830d02fa4d8212ecd2b07f20fd479b8f2d08f211f41ea8d308007151c00180011e6237340878e4d017e3c3409480c11e52) (ReplayFast.packedGroup 6 0x3112036c075189a07d40368e53189501d60348bb500da01d41698c49189607d42d4916d188a38842dd8d63121901d65838c49189601a45da81f50b521e6c2dd8c47222e34dc486406d85ce2da2034c2f716d101560fa87dc80972aac5548595190101161cf8521008a000c15c806300ca015c03080671cde37ac7a68f771e0602ac12f805500963b6c7bf818101a2195202ac045000601947a6825f1bd6018473780ab00c63c0c0338f77009a001c02589a7221211fc3dc8f7b1efa12540c2404b813e0274876404586f2445c838809d073e148201ecb6d1e46482201cc5f91219001e00383731fd618243269341268a00e4241845905a23f2415a810b0386337c50140399fd60de47ff83730c6a18249a0847b208648d498f82af1fd61934304885707e24d14364863d0c6a4d042f980390036035c08581e92342122429a807d010a06fc44285aa807341fc31e864d0462346c68282b503c600fc14d89b0806f31cc26a8c8080672b6c5e392471791001e0f68feb0c764d04304863506e611e4563853f141211fc9a282b5000e4902009c3f1001312240854007813606542f7802c8007000c003817b1e55001e79880030706001c7538dcd00663ffc796806d08c205ac01e8f2e800737340018f2b043e000c79580071d4e01b47988d550025000e01c80371e5e37340368f310716000c79984eb12a1000e01b8f2f1b9a3cc41c5804b00720c9c0048f0d1ffe3cb4003806d0006064423c894b037a4a04022404b9b9a00dc79780b71ffe3cb479a82cb1e6e0ff40038ea700660024786806d00060ecc798838b00aa19a4371806908563ca42758f330322103c831827280733cd40038d4901bd00de0018403088234ac001840300123c341ed908280631bf406a80f2801300e401b8f2f09de02ec0048e4d00623cac001804b076633dc0a5807503363ffc79680071d4e0c9c022845b099e05bc8218ecf01e200cc6e6404b959200e401b8f2f09de02ec7ff8f2d07f605fc02f80071d4e01b4044878d0296053477780371e5e02ec7ff8f2d00720fec0bf805f000e3a9c0368ced00963b3a044c037001239340188f2b008201d403080891d9e025c1348f36812f0c9c3c384110c1a155c23d8ca88113095401b80391e5e13bc05d817f00da000c0448f29012e41dc35b914d0355025e00392a31d4d02260038ea7007200dc79784ef01763ffc79683fb011210bc3899077254502260038ea7019a00e401b8f2f09de02ec0bf806d050206ac35b9077213900c601b80391e5e13bc7ff8f2d00da00c203ac039006e3cbc2778fff1e5a01b40bd8f2b006300c46e6404b819a33fa01bc0751ffe3cb401b8f2b00720fec0bf805f00963cc203ac089006e373403a8dcd1e5600e40038ea700da3cc427684610712254490a894c80eb001c75380371e5600ec01c806d0706015433386cf1e6213b46944037807205fc0038ea700da01d40548ecf254641dc35b803704aa022404b4037807202a476780071d4e03347ff8f2d07f605fc02f806d006e33fa054c0751b9a02a4777806303263cc40248fff1e5a00e41fd817f00be01b400184ed0806070457740a99b9a02cc0038ea7009201d47ff8f2d00720fec0bf805f00da1294827906b012219f43598255012f069c184827d197e3ca203fd0d7213615da03ac0071d4e052c0aa90231c9900e67ff8f2d000e3a9c7998f3100720ff479b80751b9a00cc86b866120da11fc9518ece80eb01fc79840399e6201d479b803900ff1d1c6e6403980ea3cdc0be8f311e663ffc796805f000e3a9c0018dcd006602cc86b80970cc6199c12d90af211a1ae47948f9300fe00e40ca8e4d09e63bbc1218f2f029a349c3b28f2a80ff05f40038ea700da05540048cf100fe069c1158f29061232aa04bc049015101d60038ea7012e3934056826902fa3cc47998fff1e5a017c6e6804921021b7403a4097812e3cac79880b51b9a000c1c5813b1e5d02d6134817d1e623ffc796805f000e3a9c6e68049006602cc054d04121ad025e134817d1e623ffc796805f009737340248389016641040544009800e3a9c0aa8008806f02cc6e6401388c22532004c009256200247948dcd0026011c036853b15360af4115822f1069002654d8dcd0026011c0038ea7012e033c7778063019a3b3c00480cb1e5e02c401b806d0006043c83783b3076e199479683291d1247240e88f331e4a0fdc0258f0d03663cdc0c58ad6812f004c0038ea7006e01b404b80b51b9a03bc83740979e623cbc0038ea7006e01b479683b71b9a0e2c08740139e5e3cac0a18f2f1e5601b40038ea71e62326c3378687016211843c48013012d012e0038ea702aa13bc02540b58706000c46783c91e5d01fe05c86c0808b0ecc1db83690082393201cc0071d4e01b40cb8191032a3b3c7868eef029a382a018d3750dce27da003c0450062001c79580391d9e035c03f8f2f05f2444c6e680b51016393203fc403007a01fc79a80391d9e11ec69582b31fe901fe0038031008a0cc43db8afc807b0e4479a4039806201b4695803d0052036c06e80d91dde00e403f8f2f01ca41340c740e588060e447fa407f9b9a00f406c8eef000e3cac036904d26e900e606e80db0052001c7958f311a560e0c1c28038807b001c7958f31007a0e246e6403d81ca3bbc0868dcd1e1a001c7958f310062)) (q (ReplayFast.packedGroup 6 0x15320d3c07d0cf6484a03ec1a7009e00ec03e88dd097e070449093ef034208b4499828d1b521bb437882070cba24b40d3804f007615a42b18143125e109c2d685ce840f17dc3c041c18076193400e82d5040e2c8203ec03b045e01f4326821e80fb01f411781a7009e00ec49093f705f6242c36b860b05a20a9449381f51266070403a8485125a15a40a1407d834e013c01d807d03d224b41178567125e24cc3c9918709aa24a2117c03b164208b691a810a80fb01f40a181a7009e19b4242901d124d01f600e8921034e00ec17d890b203a0b440f4923500fa15ba0d3c03b0c96069c01d8b210076192c10fc01d05aa081e3cd8569125e24cc5c6892c834f409c085403b8076249410387770cba069c0a189330fa624c20d3c933040e1ddc32e803b124a069c02788130b5a0de449741a7807624942c982070ee2069c49689350bea506449384c10d7e24d4103876f0f1e1ddc32e8771208a00ec49287a1125224c41cd85930b5247fc2be8d430b92172c0c5851d045a109420c9092840f437c49a403b834e24b449a89310076013c4998589040e464474d892f072a44ca103c931034e24b449a803b009e24cc2c484c9040e249c2ce85f50f461e840a1848b0c3602ac44e8e1f0ee21054214841b0316096c38b84df096a118c35f833906160f9c49083950cee4baa103c1a704c624b20f1c5970e7e2c020d3c93521be1dc439f8ee1126106061468180807700ec6bc873f034e3b844c541a7807616a43ca84d5237625e201dcd79007607a448385a90f2a135447f403b8bea163c0d382e70d7e467486f87770ede19743c784e911de139c115803a834f4e24499403b8b1e078c2fd85f50e7e1c5c3938207125212cc35f82eb124200741c18ee1120629ec40b89270e6e257444e8d3908c6069c05d803b0859081e2c785f505ce1afc0fa8491113a25f20f1c5fb09aa23fc494858f05ce2fbc4b582ff122a0bdc98e83568287255c4878143152a081c47c828703c62a5c3af873f1dc2053410f89550ac6388414d88de843f081c47c8a95152e1d7c82282211245081e00e8a95126e07a492f814c83c7256c00e8937152a07461468a8e80d30b4403441c3a4de44d20e0c29b11ee3d6a0dec45103a616d20d9c4b721550436325810c835703b454441a98982119a039d31d00e505fe175817e834f12d46604197896a4bd20c9c4170675063e2c487c4830b164c58941818b26452a0bfc5951a2105ee260862a82f31234440416b808e2cea0abc477187505566a3863d1fd5053e2108a78829b053417b8b54829b00745cd41438b522a52054c7170e4e02a209dc58d214104be1a8880c8233348484f83b50ee9043e76b8de302323aca027c10f1706013c5bd90df0ee21cfc7708b7e809f2e040878b8303d2295c09d804f050e03cc1bc8b7c821f043c3fa8b42821f4e5c184810f1706437c3b8877b0daa1bd40978b7b03d2295c1798283220204ec3ee823f03ea055c53d89d0827716545c0412f9702043c5c190df0eee197475885a916fd043e02782d1021e3f945bd82d10c162e0415287e716f9043e003804f821e2e0c5c0804f03ea04bc00e81e914ae0bcc729410f96a62e040878a57050e04ec5be892b00a608443658769029a49fc5bf413b96a62e044958053025e158c0878a57050e378c9b78dea821f07a4097404f809e2e0c5a9814302762df42fe86150eee0c0c097801d03d22d0c52b8283021e084209dc13b009e2e0c0a1812f1062186c3bb8303003a07a415281ed03ca2d0c52b8fa30506230c00b82108277013c00e813a829b00745a1414382862e0c027c12f1256007480e8b4313a24344176804e82872d4c24b892a825f00740a68143025d05365a9892b00a600745a18b7b1706125c30d87710ef2053434d814f06720cfc5ae8fa701d603fc868812c829f2e0c2fd903d16fd0536495849716f601540fa887d01122e020a1c01d16862d4c1688143120224ac0df90d11b85050e1688b5316f601541a0892b00a63794168860b054a0e7c801413b820e2e0a097d3971685013e2f1826316a62d745c0828d009d043e029892a821b193436440f38b5a47da078c2f717d100be058802e800f15a400340ef8ac62c8a06fc6331f9e1bd420a830f03364d4a06ece2510da3b4a06ac0d513e641e206dca111329035647889fb091a285a068c58f0fb9032e4b4935b11e102e653082f714e902d62d484d10b42081a056c01d098e40d467e40ab8b123d2204bd2df20b6418a044d1e90b12164c2c88c2d0b1216446278089012e18b430d87710e2e1c9c05485890b2231a2054c44b025d022604490b50b2216242fd8a2b22f631a204bc48f216902262c88589189d02162648d8280d301a41528b33205202140f0808924ca1c7a044c1e90c1615bc31440699fca01a2042c4231e4d01f60f381e120520a9415384231afe21a2034c1e9204e18f40f38b330c1607841529011274a480c66a92be80ab01543fa8069176901d61468591260e1b14998820a80db445c001405580da31146268055062d01b603681e9152101565b48055176a31340368a9103ea0b940f490f90fb901566268055189218bc18482b900da2a4444388891896437c54785a90ee21ddc3ca90450cba062c12d85c907ee02f433e913d060e0b6469d807480ab312c0368a91189a01542c8807583d2) (q (ReplayFast.packedGroup 6 0x392c75c400582960164002922120ce088a04bd2a700fe168c44580970c9603bc20e814b02d203d40b141698b76017c02c80051ce239d473c846108e903d6265864b02ca4d4c56a8c06812f05c41b3408d815a01fc265864b0cbe023407a922502d2025c3b281650a21025e265805f00b201740ba81b51cb2363483a80971c9e082473241698c964d2419491af0a0d03d6056808d070601fc91492a70996139c0a5805902d205cc0028ceb2002017c02c8e711cea38ac08d80f48447021c005805900ba362c72d86851cad05a60a580870016016c02e816902ca058c1118e911df23bd43428db882d3132c7d5935282c7021c005805b00be058a046c65f00fe4a9c325814b010e002c02d805f08721f84991808d002205941eb81639e1236fc74a86851e0902362dd805f00b20f4c1f28e751ce639e40028d8d1cca171c093898e80ff4a9c325807f05f202340b487e107a6058c71b42f980fe03fc07e92a700be016402e817106ce0db41e983e517f239620b8c537268901fe03f817102ce0c3414d82f8861b017c02c805d200239646c6867b0412393a17cc05f00b2400473241718996016c02c805d05f205c47178d87036a19ec04b8e2d041238c217cc07f099603f432582f880ff0c34953864b2646132c273814b00be01640b4831502c614441e68e7500fe39c41c48d8c82d3132c0b489c2862b016c02c8e3b1c6a361c7188389045d0c3695384cb0c96023421c87e12096482c0b18397081e38dc1b98d14811b192c26580fd01ee0be404681630b72142a17cccb524ad02368008e3680ff0004046805f00b239d4722807f1b190b8e07789a085a7207c17d8802815b0b4c70980ac85af465c58742a3a2923422056c05f00ba234446a80ad112a0be43ac8d42815b0b4c15188c1061a02b2151c8d105ae1f8c6bb875b0dbe0b8c3ff82a310850b8e6bb875b0db6162c171430d8c7e18dc2c388d105ae1f8c169805f00b2017418688c10b3e1ffc46a82ef1a860a1c6a2430d91a235dc3aa87231dc10b8e02c805d05de08f2151c2d70fc60b4c327805b00b2017417482e30546206c167932f26520c6c84482411c5d0be602d805f0e3633ec45242d785a6350416782d685a71fd43de82d30fea2294259805b00be016400e8cb30e5e1ac417c8895007a40743ff87e305de067c0ae42f985a61fd4452805b00be32cc39487190966112c244846501d64cbc16bc81b05fe210a169c7f511690b2e02f805900ba347c69e8d428387070c0ef90df0ee21cfc16985990a5614c419c801d054a076a0e1c2d30b320b2c86f87710e7e070a165c5fb05960b5c93889ea85af17ec16582f7104d0b4e115852b062e18449bc82d305d624ec945822b27d50b4e0fa85990fb90b2e17785990fb2459c0fa84b10bae185c3b8873f15f214c214bc9c719c109d60a881bb820e2b9a0c6c03d003904769e3803d1d5a383a01ec29706ba0544228901d007a008404d8379022a1e941698093013606ec010811505ae09c43df81170f6900f61bc81e1052e0d3c98d815106ba09d422893d113ce18241af802d10ea0b2c80e856d007903a64dc81211d1500f623e848101d241740c6811d007a01f417f891685a718244db924085970e3414bc151198a355431f863d052e14b416982cb05ae0dcc46d42d3998a0a5c6aa82b506410a5e1bc911319420a5c6aa8cc50c7a0b2c1bc9113194207a435e856d07250b2e15a868c852f1fd414b81e90ada0dda13acca10c720b2a0a8c2a503d2054465081db069e09d41d5801484eb0a940f4815103b6184422883791429076e3088451198a18e41bc81d386e6279a0a8c1d303d2011c152861108a205440ed8a1482a305440e981e9008e0a943088451003a076c4588a150a26444c16981bf0ae209d478c42d388a2184415281e903a6011c0ed8a151da1076e2b8828a83a7079c152861103a6076c08882cc83a70b4c17c85a1099a114415288c70c22074c9868ff301260fb432188f284eb09d48b190e922cd0be615281db0c2243c416982a508a2231c0f4836b1aa9076e228861103d20b4c15281db11610b4e1be837f1dd9076e66a81db0abe14a2165c45115d211ba023c2cb008e0d84574804705960a9429a88b0808f011c1528d470c222ccc16888290379011e16582a50c22114431e863908da1d5c4f38691008e1cc2165ccc50c7a409a156c379055a15148a49011055a00a400d8021004e14d44c242ad82221844156915684eb0f641d3411f97be047c13a42bd80c20194031870510221fb2140c28118850a9e43881e923e50a064bf848918c909d66d981291d9909be13a9357104209ba0d4c79f0bb606a213dc04d26bd09be13792c684eb11446aa9143090509ce29d900284df006c00f92bb0229097e4318afb110909762a785551bcd095e11880e1230109161228d991bc109167318b5681eb118407a849d0dca1a2a0bdc51502f5090e143828d14e108be54a8287247108b61529029193a236a10fc2ed0f06300a0e0ca4503be29320a8c7cf1619051630482b11ad611442a9856e82730a0c02981a50422196c88040cf9ef60ae4031806500c2019c7858f571cf6070476f82c11e82484c0e48183043e3af40678151028a04e41cc86a321464e342a08e28843f0ad47bd41c19ef6070415a8ebc83830ae40318f0b00c239ec03281512426) (ReplayFast.packedGroup 6 0xc64cb899514f626340188969016a2424164807c80630ecc2ee8995132e1efc4c685172676256c05089750062016a050c4c1011f0a9c2ee8995132e17e40508969011e07a44c683431e0e25fa050c07d014226340f4890905ce2432050d269016a242204bc2f71291023e26085f900fa242450f828705ce44b451385810cba1732046c90900fa287c1738fb880ff24244b4859b00fe01cc4ba8343132e0a1c55c407f9212023489a833900fd02364b48975068601fe4b4859b132e2674143924880b72634484896900b601fc4788af7132d01fe039894900bf0bdc03e405b9212016c173807c80b700044c38969097a26344ca85170b1617dc3dd86a10d4a1bfc385901500b625d402f89090eea0ce41a2913512fe036c8d488f101963f0c09d8cb3078a113c10a82170262064a02fc98d132a25a402d897500bb063413a405b930e12f42c585f700b31a8437c91068063079c0f080f8801b17dc0a681e9003a2e8c2fb814d0bf223ac00b82a514fa0a0c14d93470ae6355a005c04d0092083a002c58f17f500060068001000a00c4005400d8002002c184800d1172437c3b886d5011e07a43fb400d801a05a400540578b121afa005c0010016185c2fd800080171dc4822800b27ae20f43b886d500b201740f487fb05ce08f42c788cc8017002c02b877100be00040ef88b903d2016a02fd04500be01746a1405b8ee2411402f805d1a861dc436a808d0fed015e3b886d5011a002c3b8873f012e16448228d770fee01fc02b805b00be01649a682cf054a4cbc0f0888d0a5e0dc4289860f0be6028477f8e6b02ce3eba03fc07f0545028630792a5066a00b204bc7710daa025c0f4808d001a1fda046c5950119025e00688b8811b016402e8238801b000402f805d22c2437a005c85d00be01740058771208a0232005d0df0001001686f8d031aed000600280ad00be017442e80010da61bac0464001815a001400580010fde0bbc02c805d0b2a0a1c11d40058002025c00582ed00b6016402e8283000a003411d862d02ba1abc3799100800b0014005819d05f61e72006c3b10de24402002c001001a0014056805b0c160284144829b05a20a9477e8ced058d028600582ed001a001402c805d050608d436c86af150e22ca007c2d106c5000600780ad01b2000442980a100aa054417d880e8143225c056885305da016c02f805908961c940ce87b08003003432580d900b6017c02e80ef0eb21c6c09b800101ea12e467d80a105da160c8ac858911790286006864b000a0a8c05680a1109503d6056816280030364006864b01de1d6438d81370e1a1d6c358870b000a0a8c05680f5109e228c000886110ed03d606c800d0c9603bc3ac871b026e1bac00282a3015a016c02f84b919f612bc2ea80a11096224c17685890d4903be006864b00be017407a81370b0a04740778370826f016c02f889f097233ec256888f09a6054470b411d80be017408e40f580be017480a81e901ea04766a193d681eb02b442c889f11720bb425c829111990366007800500be01743e880d90e561c2c3ed8d430fbd0366006864b000a1f34151805b00be33ec3e580a1898e0472007c00500b6017c00787cd19661cac385800503d21f546bb87da801f02b402d805f01420bb44278cb30e561c2c42c80ad1aee003a050c4bf015a016c02f80590142213c659872f0d6205740cf87a6814312fc02d805f00ba34043549015196607a444d9159113d021e2fb917080630bdc41c400f83d22152005c005015a1f0c17b87c680031624007800b0002016c02f805900ba0bb426283c7144e34748ac815f02ba107c0ce803106950016002800d815a217c17b8842800b02b4002808705a2021c006805b00be016473580d91dfd021e04380a0801b0034050800d010f0bdc169400d801a021c2de860b1a12015c02d8059245203dc16882a51c6639047e4901e801b021c2de805b00ba003405082d11de50286050881e801b021c2de800d01ea0bdc3f5805b00ba01f40d282831dc62d6c77840a185fe201a04bc2f70fd5023e02c805d119a05fc42c408d9a862162043c08d010e0284047809701b3059c914408f8142023c04b40a185f644ba04bc80705ee200a047c05900ba0b4472a408d85ae021e0068087044a089c0528d4c810f016c02e8efb208e0f0c77b80f509d63be2006c05f01420164046800d012e39e2006c0d9011a028402f80591c6e410c715805d1cb204dc043808f00be01642a0855d001a393a04bc175012d036604680a100b2017c02e8e59014a38dc05182f48143028420681b502e102860468223208e0284800881d226240cc01480d921ea22dc1d640a1814245d20b8c08d02ea05c2111c67f036b0b5c0ba808d00b6016471e86471c7d05d6046923f032a064471b8aed200105c602c805d1cc2191c72e40978c8e39da046c0f500f6023404b885d02d30bdc41e4163909e0bdc41640f590a60bdc0274097859620e417b8858811b212417b8824800b0014046864b00fe132c128408d8c9601fc96484cb011a48843259233245e141a046c07f048e4a9a03fc05f00b20174684807f198e0b5c666407f9a1244fc03d8cd9045200540528d7a800b192c02f805900ba001468490bf198e34fc85e904908161432002c64b029602b4953807f011a025c96e800507ae0f841f2807702c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3245df887f07e2182c0f882d1266903262c891be8187158c9a240a78b1e2e42050c5f50d7d027e9c491ee8003000413d409d800205da049c00109bd023e000868080cb00041f5404580021e2a01fc0010e01008e00090c680431594022400d80420b440068575007e147c00c801d03d20a6c11786c300461d8201fc02105a215cc00640218042003400c82a5003a1844032890102860e7c139808f00ce208c4238873007e21940f4929705ca17ec2478bf10d4e342a047d2cd054a01940e7839f205203dc07e8021001a21a49d6854b0ae1019630892cd00420034814806503d205442b881e70a960e7c9db4065803200fc81492cd054a35b4088839f00864eb4142403f803a018c0328823108e1fcc14c8283007d0086152860b058a00841cf800d03c20a9415b804303d20074047863b11e615bc2a58868811f182c31340218042182c1529255058900fe77e82e11e89008600c801d0042008e74988468043006400e822f0536352c290400d80322a54152801d051600340108023011e07a415b814d0b2246fc7b687d9007e385442389dd173a130c1168b96807f023c8449131048239bc3568f030e0a054c4e4402380322a54011828d001a00840a190df03a21dec37a8c0313f1008e0068019152a008c0f4814d0b2200740494023856a00640a1801d053608bc6f18eb3024e3da2010c00d00322a5400e8021004608bc5478b9e8047003400e801900422a540f4814d0b22024a010c00d0c26008400c8a95003a0a340118f5d011e22fc4e09131259a09b46b84023801a184c01084cb0516007415a802305360934125864119de05cc28090f504da410c85293a080470ad400c8a95051a050c6f1810f1d660b0409380a0801b00340118019003a07aa011c28b0032007430582d1127e48a4312808f008603dc9c881e119b632e40118b70801b003400c803f13f5003600c8a95028600740a5803f17460a34176819d061e027437686ef0dea053436a86c703d2082c108829b011e29f40f8800d056a165411f863302b23aaa04ec019152a050c00e814b007e2e8c04a84b9180100fe168893f007d02562c885f7051a087a049d16f173d023e14d822f1eb900fe00c801d05a2050c0df87391e31008e00c8bfe804300640a1801d004240744b640219c0a3dec15a8a3d0372468c16091791cbe4ef4050401b88a21e4200cc019064e007415286110046023c01083810036415416682c7007e156491e855f05a23bac23c82012572211424b848b0f59006e30882a500360086052837f2729006e19390552566006c01082a50702147c4d981510129023e047847b20aa2282047c0190046044404783270702147c30880930a3e179c2f6815124d9024e2f382a52005023e2f38611054a027c9d440238032075430882a5004611ec82a85f2804b09c415a8a0280470c9c30882a500462b041c04023804e008c30882a50812005407182cc8033006401582a5004a007c1978015066621a202fc39f10d1006600c808f05a2376c01f837f0ae500fe1c08eed007d006630882a50806332c77680c9007e006404e81fd253211ec08882ab0ab600b413b81e703b900fe15285530aaa2a2a00cc0930806111401f9113011e332c04984031dda032406a82d1054a18fc00c80a70226138c94c855d25720ad402f8031137203a46d1405f803a125c02f93f48033008c00c806103de32f4220403f811e024c00e840305a200fc05380cf108a122c24b87a922261eb201fc08f1996024c00e84031dda0a9404d8113253207ec2ac855d0abe4acc7758dfd08f20ad401f80d90332030c66740d985a245cc06c8cef028d03664b692b881ab100c15283230a5a029c089929903f615640f38dfc81930074064809d197d032600e829b003a100c6658eed01260a9406488a108f64a640fe829e8193332c15285270ab21c1c94c40c381fa33a40b684d10a0502566fe851f03dd024e2018eed19960a94049809502224a6204ac0930192031c06180951996023c16882a5056a4a6423d919b1aaa03940a0825f01aa4a4a049c0931996023c15281fb0aaa15649598dfd1dd60b0406380c3012a0b4415a81e7140640cc0b6825f01aa069a047c0d90c22332c1cf82a51ada023c16240d994ee0e7c06c856f0702027c29040d994ee0e7c15285530aaa11ec7d240cb8196067c0ce8bc0819724f40d08976815b29cc5e440a9850e0a34534406d85aa1e6c03640a1a59e3da204bc2bf01c208c2047c47b0abd02363fa8bb305ee2d9a03fc1e914f601fc43d88010fca229c44183e3113101fe6af80fb06e63f2203ec59101b900c603e8097006225a4046898d0bee023c484807f11e22d244cb408f806225a4046898d0b2e007403e87bf0efe247c9a682cf03c2023c1e58d4112ea23c48da834305d23fc2047c08d131a265c018899d267e2652046c07d03d224244cb808d13c214e4047408d803a07a44848997050e00c44b4859b0f7e079405089750bf213040468994814315940f68fa31a6900c6018898d014207a448440a1932e0074018898d2322278429c807d011f2a5c3af904504422652018c99700fa023c03e803111e20ba405680a1015102b603e803111e20ba400e8301080e02a69228994806300c44bf408f92120b244ca4031806225d425a808e8143195c01881f480b702a441787351a31) (ReplayFast.packedGroup 6 0x2c602287f50106434c04193e3008a020c03a803302ba02c42d680c301be41544da40df85f617fa061c591040e29fa058c08305f62c5a041c0330b4201143fa82d111e6054427a4075808a01ac3fa8bc300db0bdc5b94033808a01ac0ae8033184201d458a808318ce07dc03680c281071e6c0614075828231ac2c987f517860a3463381510b5a023452485ca806701140ae810f00660dec04187f505a2182c0a880df054a17dc03a886b1789020e019837b021e05740418591040e1d7c08f810f0066020c1bd815d05221ba402287f515b6389c5e24083808a31c458d81f700da020a019c10f008a192c3fa90270162131c9f2806b2206011432590270fea057408b88e30065045e0359103008a192c813815d00660bec48c40b1808a192c81387f5021e057405880df0b22081c3af8117023f488c17d85a91631045e5d283f10efa2f1206fcc2518e21df462040338fea17dc14886e901be00cc5e240df851a037a087c045015a197c1bd879b02ba043c4fe8ba5184a307c0d08086821f02b402285f70cbe05742cb86bf0ebe043c08b8a1918c602544bb4117815a01140878181008a02b42b382fb246a2c6a087c65f0f362f045e48d2d178d02462fb86330d621a7c34c819f091203b40ad87d70cb204b4095816103121134399866f0cd641dc048874d05fe04fa022c045015a045c08789611942101a08bc04500d631b42c88c76821f0574022806b18da17dc63b86a1210e31d2056c045003a043c00e800d00d602b4067cb1501870bec5e140ad815a041c0ae80c304ca25ac4f8897a818702b400e81070186278c0678179178d030e08380ad00a6003417d89bd23e22c140ce8341091a1a72056c0c3003a0034083829b022e02a4a0a80ad00d6007406180a9020e003408b829b20aa04e40df811f0196014c6e04139a22605146a4411f803a041c4d289e3143204e447340ad81860074006829b022e02a408380531bc502a605480ac8187007400680c3022f24f417d89148187030c0358117003a047c9a281be823f0a2c006811f1fd618f40aa8451198a4474707810120a20d4c9ef92ba822f007400681168187007400680c3022f201442840c383c2030c82a82b505661a3431e861d0b69030e03580c303ce07847d1847108e618f431c81170c3e281a08bc5e5056d030e0f381e11f461fe464c406b83d201140ae806b01862a945108c7700fe0a1c2038c430bf223ec4f091911c3a309a061c00700d502c68598c11098a282a035c01d018601ac05888e280d70074006806b27c9020e17d8bc880d7030c00e829b020e057405480b114d225044f18ba500d6107c4578d4f01063322061c01d018602c4131840481870074083804502ba02c45348bc9179602a42ca826300d217e447d8fcf178a109c0618bc08163003486c4045808a057405891fd0fb902c625880b1008a045c0b681ed03ca167407b919106b6058c97e880907961db20b6c0b112be05a665080f6822f18b405885fb022e437c006877124e232840ba40b1808a02c404fc981013e4f12058c0b102ba1f72058c04502ba18b42fd80b1253e165454040b195862a8a022c16d008a02c42c88b7705ee05a2022c15d0fba02c486f87710e7e011477091ee808b05b40ae87dd096202c486f8771008a05cc3b691bb02eb057450e8e99187d05ce006843906b23ffc0e340b182da00340f4815d01621f749e08ca112bd02c60f48b73016205b60f4816c82e30bfc58a404583d201140b6c117162a0bfc5b9404583d217d486f8771008a2dcc50d88c5265a02c617b8153178501160a8816d21be1dc4309815d03ea1f74103859701620bdc027803b16ce03b402240b185ee273a022d0df0ef61bd43bc87210ee21aac00683830bf60bdc0d0915f231a20ac5b3830f262623a40c180b104fa01120b6c00d02ba05a43ee81f519420dea0b4c59102a62f220b3c98119421d3a0b1d1fd02b20a1c9c480f318dd057e58c93891481057634a816305d22d040ae87f516f105760b182e902be05745ba41638d2a058c4f18a1b0fea288486f87710e7e3b8450e416383d2057c4d282e914a9057e17382ef139d057686f87710e7e3b845b981e914a9034617380d082b32a849958a9e82a707a445d81e903c24cbc9a68153005a056419682a5001a076c081415983c24d340a9802d02b20b3c99782a5073e32720acc1e103d21fd4167934d054a15b46b0886882a70784167932f269a0a9406b839f25f221a20a6c7f11401050e03f800c82834984006413b870a041a09bd19918b504765ca85a917250466302807b0b4210e40ec8cf513820f3a02dc48900b5043e0068ae680b7135402d40879b521bd4043404589ae0112083c01d001a4b2a07cc517023103de00e800d020d03d622584d50952118a053c0f50b2a029a07aca5f0b122972077c0c9096a29a2074c04b090e43fa072c4b90d7d038e68685b881c31d5c1f740dd93ae163c4cd40db9cbe171206cc4d5009d035610e8e28819f01a45df90df0ee21cfc7708bba819301a45df90df0eee033c5de81e9176e421c5dd4069819e03245dc83f101aa197c03440d5801a0fc2067c0cf14ce03245dc83f1177a0a6c14382d1001a159c7ae40cf94ce2eec5df9389177903265de85ad01922edc0f48541177a299c5dd9401208a1d7c54b4023817a0fdc01140c9977a)) (q (ReplayFast.packedGroup 6 0x29ac86f8a65115a1dc2017c03500de028486f877b0dea1ddc32e83030ee21b5439f80350296037c07b8383007e03240f1893914ca2ebc1438a6d091e16bc760802f200900fe01f80ab03c61f02055c2f716c500fe07b8383015602cc144908b1f4242441fc80bb085609a40be800b8e1e002c01f40b385ee2942055c73f01be17d40f186bf0f660eec7d040a18f9e02aa037c52b23d100d606f80f7006a328403780a121be1dc42fa80e5001d028629591b880df03dc01a8ca10a5601bc2cb814c80df17d406f90df0ee600d407b8ca100de03f417b89ca80df10ec07e89de806b437c3b8873f014200d477089ea806b028456e80df006a0bdc4cd4035a1be1dec37a877706061dc436a873f0b323b04891910105064b8440c852f078208dc1058035016601bc28c82610ce607e207fd1e90d7d038640a80e10191028606f90df0ee214ac8f480a10e7e130c07f8ee112e103fe06f90df0ee214ac8f480a1098603243bd86f5033a275418740fda606003a070c4b50fb9037e86f87710e7e3b849f540cf8b2e2c02065c48709ed030e1739389170d02c619e8106815b0ad497840a9803606b499f83548037003c8bb8bdd171200c40548a2f026a02c400e8611054a4cbc167934d26523c046838dbb003604844f68ec4815345dc5ee80a925123e62054d17717ba2e2405482cf016102a6007917717ba407462984b51a8231ec054805b015902c617f8b2c815b314c0078c8b186228340d98799191902ae07f92811eea1152054cb8922d2314c25d922d15660b9c35086a50e161e3c8b48c8d09ce322c2a885a91f3216da02ec05d15062d7a02ec05d097a0bfc57f405d8bea0bfc57f842122420b9c30984e715fe291402e8421122202aa036c5f50b12437c3b887770ede19743c7806b16be2a3c27482f704f2015c99682db05b22ea450082cf265e10dc9338ef280d7437c3b886110bea139c03580a900ae01b40fa40a9a6f23fb2035d0df0eee19743b882b90bea139c2c4815103ea015c05488330b52485c547879509b20c2c12d806a8153139c0a88b4709ce05440fa85f521be1dc402b80a913b20b3c997934d086e0b6c16c8bed1de502a60548279151d02a61e784150155024e2fb8e2280330e0c00c408d84862aea041cdbd094a37ba03ecca103e901b6650800c80d317b41d04047a1be1ddc1818613127603041468210803700f400d40458b22246a007c00f00da0114869400f801e0072022c00d001f01b402287f500fa003c0a08bc4801f011403687f5179202345e1807d0b2221342d68e8d008e062c034800f174a0d0c70882950e7e0fdc21284210ebe20dc049400f801e011403687f5011a2f0c5e48867010629a203ec0a9001e01f402287f500da02345e18bc9010702d45e3407d808a1fd40368bc9011a2f0c03e8bc1174a1084007901d00d20d0c70d8bc680fb01143fa806d001e02a480e806915b602345e18bc90cbe020c5e28ba50b5a0d0c03e40a9808a1fd4036808d17862f24534837910ce2f12046c007008901b686c804505a20034903806d05ee2dd4007804521b2182c15280ad16661b5c184800d05a202a491480eb011a02c492f8c2481630034152860b0a5613043d584490282074a056c2fb228e003c022852b0c1648a416880fd16661e4414292ac815313442d0807b01060384901824e8123124c083408380f6168482584390751011604181e9008901ae183810900450116035804501222f0c63581d118d10246022806b21be1dc439f8ee10121020e041804500d602a45478091978e0bdc5ba408380d62f2417b8b76805f00bc11f406b808a01ac86f87710e7e020c7708c72810701ac2c8804503be437c3b887170e7e17ec007931d265e0b3c0758d411dc23ef42ed81f512f630fc630849508c901ae03580830122011486f8771208a07a45518c7304320bfc00e80051636021c6384091808a437c3b981e9001e17d48fe80910c9e06dc5e78aa126160b9c2d6869f18de00740399191251e30fa048c04521be1ddc32e81e901222a846308185003a058c8c88c22812316a417f804521be1ddc32e81e9152e057c0ac800d010f0b3c010408380d607a40228b7716ea4e2452a406b808a003c035864f036e31a45e78c6a80d701ac5b9407584f210541e7406b98d601ac62f80450bf6003c30b87770cba31a46968a8f184209e40b88437103901ae0228a9d18d64e24634404598ea003c0358045010e30746218b79184e01d463685970bee441c28b86f9144a2f2c167932f01d63504041406b80d62de2043d01d001d020e140917c80eb07a403a8aa516f231d410c8c770b520b9c0228c09184e0a1c0418c1d0afe1604896875f0b99020e03f8143003a2b9a03acb790bf2310c17f81431639011663b8b79008a01ae17f8b1c808b2de4006804518da31d40f48aa52322075c4f04045801e01145528b79059231d2022c0b518e900ce1a08106801f01143fa80ad06f201ac00780cf00662c5c17d8bc48067003c019807515462c6c6078bc880eb00cc056815d10ce16b453481670185003e019804500d60b44152860b053602a46a5800f1052409c31e81bd1a8d00ce02280b10f36020c9f280ad007a01d402280b10f3602b432f808300660ecc115815d01be032c0fa8591010e0fc45e080911279037e02280b10f36020c4f182fb1379) (ReplayFast.packedGroup 6 0x417840378c9e16741ad81c5238a1f82017c0f721be1ddc1818037005e1674149801724d6059a017c4b101ee21e4017403781ee4f14650876c805f260c8e9938923b100ae0f480028017000c0f4801923d6002c07b802b005e0de486f87770cba0a1c2e8921127124c2c3b886d50bf630cc8c283bf252900be8618d4105424a12015c0f70032002c8f5802b006e01140174037811a00be0798379156900ae07b800b03a22a3c995827921860de4537401981ee0064001400b800603dc00580199ffe3a6a005c00314f607b407b91eb133e1f740058b4a8007000c0158019005e00fc01d803700321f740b491b8807f12e4007403b803200ac00189d2806f000c015801913a600ec00c80370fba00ac00c8003098600ba01bc003006d00ee00c91e8806f2a4c627938918a100be51589a9271228b200cc02b000617d486f8771003228ac644802f189e130c044932d170900be0a8803d15a10066015801901ee437c3b7878f0ee2411411580030bea00bc881800f278200f401d925b006e280401f8a0e807717ec26d8003170e20cc5af91ff151e16a41cd8fbf09ba0a3c0e64037800628b46a88c2e805f437c3b7878f0ee2132465084390bf6000c007895f005e000c2fa91ff00ae134c6b489d8805f000c5168b1f18a1006600c802b21be1dbc3c78003001e36dc26a85a9145a111c4c540198056000c63c915d14464ce486f876f0f1e47fc547827f000622a40c587770cba485c0118109051e027438783f703a20ae41838d51003210aa015c02b005e0a7400190df0ee21c5c01d8b8700ba4cbc98e803701d606c202ec003165d00ee001803b170a00ac017829d0076017c86f87770cba2a3c2c4921704f210541e7804f0006017202fd0df0eee1974001804f170a34b4036403b8bf600ac01780030076017c997931d131203ac6278619001d017e00182ff165100ee86f87770cba0a740018a8f0b12485c13c841505fe0f3c01d93391a5a2bfa01dd32f086e0b3c18c85bf04a500be001861321be1ddc32e803b005e017c0308287154e2abc69682ff150a01ac0e040618006322455882ff00c1017e17f91e90006017c6448ab100c32cac068931d03e9017e0018a8f01e62ca49bf8c86805f000c01d8045005e0bfc5948a8f1655011613c90c2807740740018a5921be1dcc8f480030bea00ec0fa8b8501861a7a01dc003170e193c0db8003179e2e12015c003005626840018045151e00ec5ec40458006017a015c003008a00ac02fc03b17b500ae07b8ca121be1ddc32e8003011200ac01dc2f7007500ae0158bd8808b003c88190df0ee6000c2fa80a1182a1a7c88190df0ee2000c2fa803b05ca2f645ed8ba9019200fe2d482dc8077000c5c28b8703a22d1201bc003203a2d1a01ac4870c361de439087710e4e1c5c27c402ba42e01d4547400b8c9e35040db84cb1cfa394415a87e102de3ea407140038056077c0018151001500ae005861304ea000a005c317001600ac01a803b006e2d845b181d1167900ee01590df0ee21c5c39f803b0016437c3b8873f006a3b845b0403ba0c206a201ac02b21be1dc48228773001614ac2fa9103006a00dc01d803f0d3e0b945d782d91a7500fe86f87710bf61dbc822800b08ba0bdc5d782df1a7500ee17b8bac806f437c0f18770806b002c01590df0ee21cfc7f480cf265e03ac167852b2206437c3b887170bea003c8a0925b18523504502402b80160a9400181e7008a437c3b8873f20aa0784770852f0a262244434400b862e002c07b8ca1000600fc00f8afd265e437c3b8873f1dc21dcc00780370069007e1a6802909a201ec94b80ad066e007c01582a500bd002e86f87710e7e3b840054037897217ec01b917b1776025462c4037928a024c4c9403593ae0bdc4f5400b81ee00d421c84c900060c5c01f8061006e01e42d0800b1ffe0f9a005c0f70016000a01ac00301ee0c5c01f806101ee32840fa90df0ef21c8401a8770806f000c07b8ca1062e437c3b8803f00c21de439085a100c607140fa803580764f9c6b98207006a320401b80ca8077003c0fa86130006437c3b8932f02a600ec3ee899905d2205a031c00303ce002c07b4061849e046416781e700f613440f082b525d225948bc9125103900fe07b8ca10006437c3b8873f0b42018c03080670a5a0054770883b05ee216c9978f2702923f1201dc0eb0e2e3b9401acb6b1426459462c400b855a3dba001d0df0ee21cfc770803b006a002c0ef90df0ee21cfc15c852b0c264d34167934f03de439c829800303aa03547a6856d262e3d342a78f4e807700d486f87710e7e3b8455d40358386002c0ef852b005f193c16782a506364d3c46482c3228a1d22005c035007e437c3b887770e7e1974005908b1dc20bdc5c8400ba1be1dec37a87770cba0c0c3b8873f006a070c273802f076603dc1c1803f01be184c17b803b00163b845c8400b9f420a242d885af034610ac17e800a807f003c01f80df0a5605a4070403f806a070c273802e806b037c29585f501ee00fc27390df0ee222b401a80b3194207d407f4035807e139c07b80df0a56205401a807d0fb900fe07b80df0a5600fc40a87dd005e3284077403f85ee03dc1c180df0a56297c3b587e9149e0a342fd90df0d6a3a143ee877b0b5e16c437a8da909e202ec04786e322aa00ba01ac0df0386))) (q (q (ReplayFast.packedGroup 6 0x3b0c6aa811d0c1203a4137411d823a055429d8d54823b098c2f1860908a2040407d937b0a460acc2f940a38146414497d4119910a362407e899081d3046407485e3001903a607481198c220544228811902024b4c3c841198c2205442288d471aaa18e493640e181c2017a08bc56d0056027c2dd8f7f056a3afa068c0d112a500ae3fa90b701d64cbc03387f5022e03ac997803101da00ac01b41179ca203ac0db864f063e4bdc73e81b7099605bc0ca864f15aa40e494e83d10f09041e1c3810680a30144083405380a6041a087c48d020d040e213810681fb0e2c08340f7890a041a07ad03b14a501a60348daa81b745e406d40f381d626e2034c5e900d101fe2f1807e81e312d44b740ef863a0d9a068c52b0bb102be16d864880f712d4007403b801e12e401b807b05ee00ea03dc0af11da0342015c2ff0055019e03c82ff00950066033801905ee01ea000c001026d006e000801a81d300040a140e58002047203fc00100fd00c6000803081c7000415340e1800203c205cc0010171037e00089e081bb00041f140d380022362068c00112c1032e000883e818700041ef40bb800247ea059c001093d02be00084068117000404540ad80020c42055c0010a1d02a60008524814f000415440a18002259a04fc0011925027600092c28133000446b409580022d32049c0011605023e0008a8c811b00045d84089800230e2040c001145101f60008a3680f700045f3407980022c4203ac001153101ce0008abe80e30004556406f800229d2036c001190901ae0008b2680cf00045c9406380022d92030c00114c1017e0008b9480bb0004569404b80022dba023c001108101160008a4c807f000459c403b800227ba01bc00113b500ae00089c48047000462e401980022e4c0158c5b13ca000400c803b1726003c0118a35026a0ba400e88d303e6134c9a6932f03c2336c6d540238002325400e800f00320a7482a8c83096600c401b8c370842008c997931d01d6316c9ce896e807700040f48870806f000400780190436328464181f518b6016c0d58a34806b00041a181e9003500ae0c6801980022af400e8019146a00ac03f8c5b10de17e401a8c3716923252015c001157a006c01589e110ce3252015c0010032234c011934d265e0b3c15288c921c6040c1cf88b0804700044df40198002006400e802300fe07d401a91fb005500d6000801d00fe316c2fc8abd17260b9c8c88c9511f62782015c001003a008c03f8c5b0bf200646418abd17260b9c0fa86a10cba30dc0c28c948047000400c8c9500022af400d85f722d2320c00e8b9305ce0a1c43389e1029e30dc65081f50d420d9448683030b49006600c8e7d000232540398c5b0bf2007455e8b9305ce10e461b84c111f60bfc4f08087166d00660008073003a2af400d91691cfa105421c8c95050e02a4924400b80162adc1468a6e80170a0c1438be08007292c1468a3a8003000c00580350002021c07b40018046000c53d85fb0046000401580f71942006201ac00303d2000c0118a7b00462b446508a630bf6000400cc37b23d600646704023806a008c5314035804600040fa80350056323c3b18913006e4d5455b4037a712296c17f8a46806b008c000800303d2437c3bb8703006a4324995803705fe292a01ac5fb03ea00d401d82e719c2165417f8b34807748445c84035a1be1ddc38181f50b1e4cac01a8762806f146c51c40358a364efa011c00121be1de439087710e4e1c5c0fa800b000617d40f482cf265e03ac01180350d7e00ec01b800e8077184c47e82e7102d00de07b802121be1dbc3c787710e2e3b9459f8054806b07a42c391eb009603a487f802f81ea003a011c00b01ee000c1678021265e03ac0f4800121be1dc438b81f50bea006435f80e921fe3b940074019a7f226ac4d7400b8002000c00585870b3a14f400c81e502ae1f7200cc003001616740f490df0eee197400082f327d6115c6968b4a8017002c0018001003212c40f491eb0fba000c0118a7b0006000400c81e921be1de439082f308ae2d2c4709139001d008e00181e9138d006625881e901ee437c3b885f523223284268800f0032194c35f4019809623d487f82f7006a0372005c00303d203dc86f8771000217d40058019194207d44e386bf11ea0bdc05340198016000c0f4800123d6271c1bd87dc802f0264069400b8002002c30980170132194458540178016000c53d81e925ba07b4040800103ea052c86f87710e4e184c2fa8651053647ac32086bf001e1b0c109857b05e64fcc0578fd48017000c53d80010c262d3c00b80470cd900062fd800b0056000400c91eb013e0a5a000c0010006506407b40018bf6000c005802b005e03dc0f6803723d633844d785fb0006002c015802f01ee07b401b91eb19c20004177938924220de45184001801e17ec001800b005600bc07b81ed006e47ac6708001151e0112000c5fb19c203dc1c1830921be1dbc3c787770cba0c0c3b890450e4e139c147827f008a16a48ff921709b6062c000820d00920274011870f0da210ac1cd803f1f7e15f428e87408003437c3b7878f0bf6338402291ff0316136c3bb865d242e0004387803b085501164d6896322f6241201fc5a907363eb42ed857c807717ec67090df0ede1e3c3b885f527f2273403885a923fe136c8bd82dd0316) (ReplayFast.packedGroup 6 0x4a010c00d0032139c010907f004e0fc478e800d0032042c00780f1024637fa013c00d018a036a010c019001a3aec6ff927d1db90016002800d000200840138009056a006436483f1021635d475d80ed0b564a9c1268aea804f00340008019222e197c36440058062001400c8023023604846cf4005804200ac0188019000a00040068009012e18242f5823108b217cc0148027000e1b2432f8528800b003400c8e87000a36ba018c2b5001100ae0068019005600c406b8cad0a121b22018c00d00323b246d78129021500ae00680190056367c6e38125021500ae015802f8032008a015c129024e3a7a011c00d021500860068019021600340298dff021e0fc200fc10f0122015200ec0531b41006e00683f0803300041688008802b475491b400980021fd4004400d8fea0002004c00100120034930800100120a9430582c7058a00040068015005a1a3408881130c7a4e940e79071240648a4052804309ca01a2004c001021600241cf801900a607a42b485e305360af495891170c0e268c1ba851f03da18ec0e782b7276e04bc95f4019801207a414d92e700323772004c0090036002401683f1002a1b2407b8de88037014c085400995960054364801b005a0fc400480010d1a00b41f8801d05360e3c1c88f710686092c299856a803b00042b391171e25006e9a0800080330a1c1418132802b09240004005824e042a000c02d000a010400a80190b5200043089379008210dc167801d002a00842dd8f4f1aca03742904001800a00642d4801b000a000400a82ff008a01e4173803880370014000801500320184934801b003e013c0118041000a01640318019003a35041bc82cf01be003c3a5805c8047001400a8061000200642d4804b0bf228cc01b401f800a00642d4804b0bf2000400a80e3003e1d7c35f80a7000a006401180630ea6003a011c04b002a01840028001003249a400d8031091216a400f87670e421d7c39387170b3a00ba00fc01500c2001414380e30b95000602081f500020074948803a800301ec00c8041003a00ec03f81f50c9e06dc00a800500ea02cc00082c905fe006c03c932f059e10dc76c802109423d3a00ac019000a07a400d80150b5227d499f802303ea007c16c924480470014020802303d2006c770873f059e193c0c7402380ce00d417f801500c607a400d802b019e1cfc01a801501ca008a015c0cf0e8a1c541a1802b008100d600281e90036005402080930686033c3a2873f0e2a1d7c01a806b005700ac01e40359a5a0062011c75f000a038c2e482ff003d00560078035072a010401180150435008e00c81e9003600d41ce80050b52008c01d80410612038c8438ee1248a27d43cb873d0e7e00fc3af85cb051e015c0578649006e011c0988693021241ca02bc04f05d2020201fc2ff01b2180a01ac019000a16a40f48af50035008e002808f0031007e027842100c50016002801f00fa0ba402f401f80820014318802301c6017c1738073053a01b400f808903d2006c01a808b265e03ac060924308d1007e018805b001d001602b806d03ea008c2fc80e300be001403e86a5202a1bdc007400580be0014020806f003e0bfc01f401f81320074167801f049d01be02b805f008201cc00c808b04320b3c21b80c11e95015e00284c90082193c0158023003a10e402b87e1001e39f40cd805f096a141c03e902b09a604d42554059803a4bac8c8809f0d05015e225800e800b022400c8023000a006c07185f909820162002c0e3004617e404484c10d421c2c020801d03d2001402f82ff010e00fa002c0730032037c002821900bd01060708019008202742fc80e30b5200ec06580570d421d7c2e580a116a2028a020c04101c2038c037807101560b940258063051a07a400d801901ca43dc883407180de010403882f700fd01c6038806f00820384071809d011a0bdc031408d8bf2026a038c071017101be0648041011a038c04a84c100e201bc2fc80e1013700642d480f90145025603880950082023403780c901c2006404d80a383d2006a04dc5a906860b647eb407180e20324020808d01c2038c0548095144e1c2c00c85a904323efc007407f80961304031407181c2010400c85a905ee012c03185f909821782020c07101c206ec071800d003201fc06f809f0b76023c050829b01a6356c02083952255023e0f480b5003501fe00c800d2322006c05a8019059202e2038c0e10376038c0068095051a006407285cb0ebe4114038919124be006a038c01901be46f41ca80150082006c05a80d28083167474d8b4e807b065c007402d805a00f400e402d805a03a40dd403d805a0104a0c8379022e037c00d9113067200f465080bb203a00ec061870880830de4016803d194202ec07480df00fe006c28a901d0076010405685ad10ce01c4047872d0089010600d851506c900b608e860908a200b40808041194200f49bd8790808301040748609005a114404d832701463f4204dc041023a331431e856f1fd50106016845106f20df41bf8041198a18f431c868d1fd60ac47fa404181d21824016837f08a20de407d8101023a3b9c9ef809b20fe120c272900d02720922016d01d023a1fd40748d491aaa3b0c0df812b226e4d5c410811f06fa00b40a38041087a04642d5412b9a8e18e46aa811d0c12114401e926c823f)) (q (ReplayFast.packedGroup 6 0x19b402780090406081478b84988013001c0008009009e007402080210cda00f41c78df3068601640058035014a027403d80a309ca1262005c001009e002402180210cda3784005803100a23684076805e803b001c6e88009003207dc01b80390b22009c30084fc80130064000804f002a02041468de100f6007c7034007800e000600c802b007a006c0118001007e0024040828d003e011a000c0010091002601e803f00320204015802300a6006c08785bb015a169c7034001807a0064011801b021e19b40298063000200fc1be80571be6002402a801d01da022a01dc019010100b601d828d1661004e01680128007012c0014009805a002202bc02d00ad016e016836e80ab00b4077401b805a006a028c04b2591013e0258070809b00b409e401780961684039806f08720214264808f0112064467c80170131011e0878046809702e401e40498ade00f2023c0531bc201ec70340338066005201ec02f007a011c076801901d6022c03c8049011a03cc01e40498c7a01b2023c02d0032006a01ec079005a00f402d8045091200c475e40458032026a01ec019013600b400c801b091206944a7800e80670a1c03f402b803200563228014804f009c2d4805d05ee2b3a013c689006d0086016805a803f16b400f85b300322cd200fc2fb0b6616b402240138046006c244809a802336946da811b1c0d00261898008801b025c0044005855e0022000c02d001200440098001007a00fc2a083670a9e15542a4801f001a009c0158005006600d47ed826b0456095480080211bae2bc406a82b90576095c6d64021809a03f47c58f511f0207242bc83fd01aa014401040339bbe03f47b0402b9e7203f46e74005801a000401e8013007e00441b38259000a37c405e80311b3a0024000803d007e00441b38013001a37c42a78df907f2009c00f86471bea11e42a980971b5a061c08d8064800b009c000803d002603f40024027801a000401e803f00220d9c2aa8df31e764b5c0048001007a004401f83670a9e00347c880130aaa3cec1338f871be602dc02483f90a8209e401a8fdb1ea608ac0e490011f0615e406a8021860a3862006c009000200f401f80110aaa153c0068021004e041c6f08dd11c0e00d47ed826b0456376480081c91bf6493c9908d0e804f0084000803f007a00440098dff00a60342010c001007a004c09d8004803f19b42f5813b0bbd004682a8009005a004c00080690022012c047808906fa132490580a319f200f468a816b07d10046004802d000200f40088069259205aa008c0190012000401e801306fa0dfc4ff8069259200d4016803f033602cc7e285870022008405f807707ae4b7495e825d01ea003c0d7808303ea007c081809a803f08cc048801f00ae117c04340219a2a0fa2008c013217a0042009c02d018e000400981ca801b00341468bf5185e02c46284013800200f4201918f002641540514013800200f401f80af00260024000803d20be00fc0048019123a0ad47578ddf1ec6049c01140138012000401e86790a9e00fc0348013014200cc48e809f021e3e3200fc05b014247d2001cd931dce4b22000c009056a0064030806b00ce02a400081e103fe029c025807d000601d431d85c10ac2079c4ac816525e5000601680008007019c025863d01810006000805b00c201ac033801f01524ec400c807f00060056055803680070a1c7b4848900450006030806b0002019c025807d004200640fa819b0006005417d8a3e802b0bac00a82fb1611000e030806b0002019c025801903ea066c00182eb00fd000e030806b00ce01f4010802723d217e48fa82fb0005009e2fc8283061e03fc3764021801218f431a863b00c2147c015812f1f920ad405d85d2803f01840358067003207d40cd80550bf2008404982fb003d0086030806b00ce07d40008055004e024c030806b00ce00842ca85f90d3e1c8c003804f1dc2011a00fcb251486165490e400180320184035803500ce02a400f80011ed1007e01a809f003e40dc949402b80564942061c0670a150306251808c8177039c80b4065819a0aec0324001800203dc00d4083827603f40418df4817301a400440b5803208c2059c019015e37c40298022815f006402bc01b0066021a006c05b006602c402b4003801a000a005c00d001502b600690cc8157003466940a9801a45e2000c10d0001001e0038000810b021400040a7801a26ea052c00d1381028e4da8000814300344ea409f801a23da04ec00d2261026e00686c8813300342e14095801a15aa049c00d05e502460068b4a811f0034602408d801a4682045c00d0b5502260068ca6810f00345654081801a2b3203fc00d25cd01f6006939080f700349a54079a68a000203ac00d1cbd01ce941800080e31a44000406fa0960002036cfeb000101ae311800080d3188400040678c960002031c60900010186303800080bf00344f4405d801a2b8a02dc00d019101660068baa80af00345d4404f801a2f32025c00d037d011e0068bd0808b00345f24043801a250a020c00d17ad00fe2b18000807b159c000403b801a2b8201cc00d15bd00de0068ae4806b003414d402b8ad20002013c00d14d500860068bd28027000400682e2800b00c4002800d00320084009810b1bfe000402980191f2e159c88b8aea80430084009c00d0032) (q (ReplayFast.packedGroup 3 0x4c0044003808a0004027802f000601cc012800509c6030c2658015001d0016003801900120454828804d0036021c04a83431b8a04946ce4003805e0044001800b000e0064004937b00c600c40028d9100b636b4230801a80170004003800326f6018c02780b5001a00a422c89e68007000403784e100060004003804f23d2001c00c8081010e00cc0054003800210e40018016802b006400d808b089603b400380190102021c0bd8094802300040278011000e09e400c80150102021c2c8800a80230004004811b020a0064027801d0062365c12282bb005a007c2dd8010803b006488b400ba23e2232004c0010032) (ReplayFast.packedGroup 1 0x1009e00ec00180050056164400388ab261e1d7a003c20910fd00160038019010d000e00184e70032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31357 : (runProg 6 (evenMask 217) (s31357,get4 s31357 0) p31357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h99 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4248,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5006,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R Z5685 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6876 u52 52) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z296,(R Z4540 u117 117),Z296,Z296⟩,⟨Z1191,(R Z5260 u109 109),Z1191,Z1191⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z5847 u117 117) u120 120),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3390,Z7041,Z3390,Z3390⟩⟩,⟨⟨(R u90 Z486 90),(R Z4777 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5460 u117 117),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2490,Z6244,Z2490,Z2490⟩,⟨Z3661,(R (R Z7358 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5569 u93 93) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2743 u61 61),Z6708,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3873,Z7803,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4372 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5034 u109 109),Z1049,Z1049⟩,⟨Z2044,(R Z5726 u109 109),Z2044,Z2044⟩,⟨Z3115,Z6898,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4636 u109 109) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5288 u109 109) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2304,(R Z5964 u68 68),Z2304,Z2304⟩,⟨Z3443,(R Z7078 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z555,(R (R Z4813 u76 76) u93 93),Z555,Z555⟩,⟨(R Z1658 u94 94),Z5489,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6336 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3729,(R (R Z7484 u52 52) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨Z1893,(R Z5595 u120 120),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6744 u68 68) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3993 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4413 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1103 82),(R Z5214 u109 109),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2079 u120 120),(R (R Z5765 u109 109) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6934,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4687,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z5419 u93 93),Z1375,Z1375⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,Z7173,Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R Z4832 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R (R Z5513 u93 93) u109 109),Z1726,Z1726⟩,⟨Z2613,Z6476,Z2613,Z2613⟩,⟨Z3778,(R (R Z7628 u52 52) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z808,Z4960,Z808,Z808⟩,⟨Z1942,(R Z5625 u109 109),Z1942,Z1942⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6782 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5233 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2151,(R (R Z5819 u109 109) u117 117),Z2151,Z2151⟩,⟨Z3351,Z6981,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4739 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1461 31),Z5438,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u107 Z2432 107),(R Z6132 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3598,Z7294,Z3598,Z3598⟩⟩,⟨⟨Z678,(R Z4852 u76 76),Z678,Z678⟩,⟨Z1755,(R (R Z5538 u93 93) u117 117),Z1755,Z1755⟩,⟨Z2661,(R (R Z6564 u28 28) u52 52),Z2661,Z2661⟩,⟨Z3828,Z7707,Z3828,Z3828⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4981,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1966,(R Z5644 u120 120),Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R (R Z6835 u68 68) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z976 20),Z5010,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5698 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6883 u52 52) u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4563,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z5264 u117 117),Z1197,Z1197⟩,⟨Z2255,(R (R Z5857 u117 117) u120 120),Z2255,Z2255⟩,⟨Z3417,(R Z7049 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z515 u43 43),(R Z4782 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨(R Z2502 u108 108),Z6272,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3671,(R Z7384 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4890 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z5575 u93 93),Z1833,Z1833⟩,⟨(R u62 Z2774 62),(R Z6716 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3877,(R Z7810 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4384 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5040,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2049,(R Z5734 u117 117),Z2049,Z2049⟩,⟨(R (R Z3121 u108 108) u122 122),Z6902,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z334,Z4649,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5294 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2316 u61 61),(R Z5984 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3451,(R Z7103 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z564,(R (R (R Z4818 u76 76) u93 93) u109 109),Z564,Z564⟩,⟨(R u65 Z1692 65),(R Z5495 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6408,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3737,(R Z7578 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z780,Z4931,Z780,Z780⟩,⟨Z1898,Z5602,Z1898,Z1898⟩,⟨(R u63 Z2827 63),(R Z6753 u68 68),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5218 u117 117),Z1112,Z1112⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6942 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4700 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5424 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z6057,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,Z7197,Z3512,Z3512⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4836 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1735,(R (R Z5517 u93 93) u117 117),Z1735,Z1735⟩,⟨(R u99 Z2642 99),Z6492,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3784,(R Z7646 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R Z4967 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R (R Z5629 u109 109) u120 120),Z1951,Z1951⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6789 u68 68) u108 108),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4080⟩⟩,⟨⟨⟨Z247,Z4488,Z247,Z247⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5239 u109 109),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2162,(R (R Z5824 u109 109) u117 117),Z2162,Z2162⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4744 u76 76),Z436,Z436⟩,⟨(R u62 Z1510 62),Z5443,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2456,Z6172,Z2456,Z2456⟩,⟨Z3611,Z7302,Z3611,Z3611⟩⟩,⟨⟨Z689,(R Z4857 u76 76),Z689,Z689⟩,⟨Z1760,(R Z5544 u93 93),Z1760,Z1760⟩,⟨Z2706,Z6628,Z2706,Z2706⟩,⟨Z3832,(R (R Z7728 u52 52) u108 108),Z3832,Z3832⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4986,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1972,(R Z5650 u120 120),Z1972,Z1972⟩,⟨(R u121 Z2959 121),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4344,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5016,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5709 u109 109),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6888,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4576 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5270,Z1202,Z1202⟩,⟨Z2259,(R Z5864 u117 117),Z2259,Z2259⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨(R u107 Z535 107),(R Z4802 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1649,Z5471,Z1649,Z1649⟩,⟨(R Z2506 u108 108),(R Z6288 u52 52),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3690,(R Z7421 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z740 71),(R Z4896 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1850 99),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2783 62),(R Z6731 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3881,(R Z7814 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4396 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1080,(R Z5047 u117 117),Z1080,Z1080⟩,⟨Z2055,Z5741,Z2055,Z2055⟩,⟨(R u62 Z3193 62),Z6921,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4660 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1317 90),(R Z5300 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2348,(R Z6008 u68 68),Z2348,Z2348⟩,⟨Z3458,(R Z7124 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z603,(R (R (R Z4822 u76 76) u93 93) u117 117),Z603,Z603⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5500 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6436 u108 108),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3754,(R (R Z7593 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z794,Z4935,Z794,Z794⟩,⟨(R (R Z1923 u109 109) u117 117),Z5606,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 Z2834 63),(R (R Z6760 u68 68) u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4440 u109 109),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u82 Z1121 82),(R Z5224 u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5776 u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6969 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4715 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R (R Z5428 u93 93) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2394 126),Z6092,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z7223 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z657,(R Z4842 u76 76),Z657,Z657⟩,⟨Z1741,(R (R Z5524 u93 93) u109 109),Z1741,Z1741⟩,⟨Z2646,Z6516,Z2646,Z2646⟩,⟨Z3801,Z7662,Z3801,Z3801⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4972 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1955,(R Z5634 u117 117),Z1955,Z1955⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6814 u68 68) u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4095⟩⟩,⟨⟨⟨Z270,(R Z4504 u120 120),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5243 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5829 u109 109) u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3376,Z7010,Z3376,Z3376⟩⟩,⟨⟨Z462,(R Z4749 u76 76),Z462,Z462⟩,⟨(R Z1521 u26 26),Z5448,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2469,Z6192,Z2469,Z2469⟩,⟨Z3617,Z7332,Z3617,Z3617⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4864 u76 76) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R (R Z5559 u93 93) u109 109),Z1764,Z1764⟩,⟨(R Z2716 u84 84),(R Z6668 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3859,(R (R Z7744 u28 28) u108 108),Z3859,Z3859⟩⟩,⟨⟨Z917,Z4991,Z917,Z917⟩,⟨Z1976,Z5657,Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z6858 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4360 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R Z5029 u109 109),Z1032,Z1032⟩,⟨Z2033,(R Z5713 u117 117),Z2033,Z2033⟩,⟨(R (R Z3094 u28 28) u64 64),Z6893,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4624 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2264 u43 43),Z5878,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3434,(R Z7064 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z548,(R Z4807 u76 76),Z548,Z548⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5484 u109 109) u117 117),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2516 57),Z6308,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3710,(R (R Z7451 u28 28) u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z754 u95 95),Z4922,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1876,Z5591,Z1876,Z1876⟩,⟨(R u62 Z2790 62),(R Z6737 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3885,(R Z7846 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1099 u18 18),(R Z5208 u93 93),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2067,(R Z5750 u120 120),Z2067,Z2067⟩,⟨(R u126 Z3198 126),Z6927,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R (R Z6024 u52 52) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,Z7158,Z3472,Z3472⟩⟩,⟨⟨Z620,(R Z4827 u76 76),Z620,Z620⟩,⟨Z1712,(R Z5506 u120 120),Z1712,Z1712⟩,⟨(R u82 Z2599 82),Z6448,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3762,Z7607,Z3762,Z3762⟩⟩,⟨⟨Z804,Z4955,Z804,Z804⟩,⟨Z1931,Z5612,Z1931,Z1931⟩,⟨(R u63 Z2842 63),(R Z6767 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5229 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5783 u117 117) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R Z4734 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1449 31),Z5433,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2411 63),Z6112,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3533,(R (R Z7253 u28 28) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z670,(R (R Z4846 u76 76) u120 120),Z670,Z670⟩,⟨Z1749,(R (R Z5529 u93 93) u120 120),Z1749,Z1749⟩,⟨(R u99 Z2655 99),(R Z6528 u52 52),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3808,(R Z7691 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4976 u93 93) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1961,(R Z5639 u117 117),Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R (R Z6825 u68 68) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4103⟩⟩,⟨⟨⟨Z292,(R Z4524 u109 109),Z292,Z292⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5840 u120 120),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3384,Z7026,Z3384,Z3384⟩⟩,⟨⟨Z473,(R Z4772 u76 76),Z473,Z473⟩,⟨(R u31 Z1558 31),Z5454,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2480 u64 64),(R Z6220 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3633,(R Z7339 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4877 u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5564 u93 93) u109 109),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,⟨Z3863,(R (R Z7761 u28 28) u52 52),Z3863,Z3863⟩⟩,⟨⟨Z943,(R Z4998 u117 117),Z943,Z943⟩,⟨(R u7 Z1987 7),Z5665,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6862 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4315 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5007,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5691,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6878 u68 68) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z297,Z4548,Z297,Z297⟩,⟨(R u20 Z1193 20),Z5261,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5848 u117 117),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3412,Z7042,Z3412,Z3412⟩⟩,⟨⟨(R Z488 u76 76),(R Z4778 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5462,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2495,Z6248,Z2495,Z2495⟩,⟨Z3663,(R (R Z7360 u28 28) u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4885 u76 76) u117 117),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1818,(R Z5570 u93 93),Z1818,Z1818⟩,⟨(R Z2744 u61 61),(R Z6712 u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3874,(R Z7804 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4376 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z5036,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2045,(R (R Z5728 u109 109) u117 117),Z2045,Z2045⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6899 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4639 u109 109) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z5289 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,(R Z5968 u68 68),Z2306,Z2306⟩,⟨Z3445,(R Z7080 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z557,(R (R Z4814 u76 76) u93 93),Z557,Z557⟩,⟨Z1659,(R Z5490 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6340,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3732,(R Z7486 u52 52),Z3732,Z3732⟩⟩,⟨⟨Z775,Z4927,Z775,Z775⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6746 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4415 u93 93),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨(R Z2080 u120 120),(R Z5766 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6938,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4695 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u95 95),(R Z5420 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2367 62),Z6044,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩,⟨⟨(R Z647 u109 109),(R Z4833 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1729,(R Z5514 u93 93),Z1729,Z1729⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6480 u108 108),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3780,(R Z7632 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R Z809 u76 76),(R Z4962 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1947,(R Z5626 u109 109),Z1947,Z1947⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6783 u28 28) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,(R (R Z5820 u109 109) u120 120),Z2157,Z2157⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4740 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),(R Z5439 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2434 107),Z6148,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3608,Z7295,Z3608,Z3608⟩⟩,⟨⟨Z679,(R Z4853 u76 76),Z679,Z679⟩,⟨Z1756,(R (R Z5539 u93 93) u120 120),Z1756,Z1756⟩,⟨Z2694,(R Z6565 u28 28),Z2694,Z2694⟩,⟨Z3829,(R Z7708 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R u82 Z897 82),(R Z4983 u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1968,Z5645,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R (R Z6837 u52 52) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4332,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R Z5013 u109 109),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R Z5699 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1199 20),(R Z5265 u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2256,(R Z5858 u117 117),Z2256,Z2256⟩,⟨Z3420,(R Z7051 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4799 u76 76) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u31 Z1608 31),Z5468,(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R Z2503 u108 108),Z6276,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3675,(R (R Z7393 u52 52) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4891 u76 76) u120 120),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1836,(R (R Z5577 u93 93) u117 117),Z1836,Z1836⟩,⟨(R u62 Z2777 62),(R Z6719 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,Z7811,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4389 u93 93) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5043 u117 117),Z1076,Z1076⟩,⟨Z2052,(R Z5735 u120 120),Z2052,Z2052⟩,⟨(R (R Z3123 u108 108) u122 122),Z6911,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5295 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),(R Z5988 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3452,(R Z7105 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4819 u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1694 65),(R Z5496 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩,⟨Z3738,(R Z7589 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z783,Z4932,Z783,Z783⟩,⟨(R Z1919 u109 109),Z5603,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2828,(R (R Z6754 u28 28) u68 68),Z2828,Z2828⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4431,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5219 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2089 57),(R Z5771 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),Z6959,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,Z4703,Z387,Z387⟩,⟨(R Z1392 u95 95),(R Z5425 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2390 126),Z6060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3515,(R Z7198 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z652,(R Z4838 u76 76),Z652,Z652⟩,⟨Z1736,(R (R Z5518 u93 93) u120 120),Z1736,Z1736⟩,⟨Z2643,(R Z6496 u28 28),Z2643,Z2643⟩,⟨Z3786,(R (R Z7648 u28 28) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z828 1),(R Z4968 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1952,(R Z5630 u109 109),Z1952,Z1952⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6791 u52 52) u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4083⟩⟩,⟨⟨⟨Z267,Z4492,Z267,Z267⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R (R Z5825 u109 109) u120 120),Z2171,Z2171⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4745 u76 76),Z440,Z440⟩,⟨(R u62 Z1515 62),Z5444,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2459,Z6176,Z2459,Z2459⟩,⟨Z3613,(R Z7303 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z696,(R (R Z4860 u76 76) u109 109),Z696,Z696⟩,⟨Z1761,(R (R Z5547 u93 93) u117 117),Z1761,Z1761⟩,⟨(R Z2713 u120 120),Z6656,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3833,(R Z7732 u52 52),Z3833,Z3833⟩⟩,⟨⟨(R u82 Z909 82),(R Z4987 u117 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1973,Z5653,Z1973,Z1973⟩,⟨(R u121 Z2960 121),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4348,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5017 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5710,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R Z4579 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,Z5271,Z1206,Z1206⟩,⟨Z2260,(R Z5866 u120 120),Z2260,Z2260⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨(R u107 Z538 107),(R Z4803 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1650,(R Z5481 u109 109),Z1650,Z1650⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3691,Z7423,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5582 u93 93) u117 117),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u62 Z2786 62),(R Z6732 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3882,(R Z7817 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4397 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,(R (R Z5051 u117 117) u120 120),Z1084,Z1084⟩,⟨Z2056,(R Z5743 u117 117),Z2056,Z2056⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6922 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4663 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5301,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2351 62),(R Z6012 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,(R Z7126 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z606,(R (R (R Z4823 u76 76) u93 93) u120 120),Z606,Z606⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5501,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u82 Z2590 82),Z6440,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3756,(R Z7594 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z798,(R Z4952 u93 93),Z798,Z798⟩,⟨Z1924,(R Z5609 u109 109),Z1924,Z1924⟩,⟨(R u63 Z2836 63),(R (R Z6762 u52 52) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4443,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1126 u94 94),(R Z5225 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R Z4716 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,(R Z5429 u93 93),Z1427,Z1427⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3527,Z7232,Z3527,Z3527⟩⟩,⟨⟨Z661,(R Z4843 u76 76),Z661,Z661⟩,⟨Z1743,(R Z5525 u93 93),Z1743,Z1743⟩,⟨(R u99 Z2647 99),(R Z6520 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3803,(R Z7663 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4973 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1956,(R Z5635 u120 120),Z1956,Z1956⟩,⟨(R u57 Z2935 57),(R (R Z6816 u52 52) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4096⟩⟩,⟨⟨⟨Z287,Z4508,Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z5244 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3378,Z7022,Z3378,Z3378⟩⟩,⟨⟨(R Z464 u26 26),(R Z4769 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u31 Z1554 31),(R Z5450 u117 117),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2472,(R Z6196 u28 28),Z2472,Z2472⟩,⟨Z3618,(R Z7333 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4865 u76 76) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5560 u93 93) u109 109),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6672,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3860,(R (R Z7746 u28 28) u52 52),Z3860,Z3860⟩⟩,⟨⟨(R u20 Z922 20),Z4992,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,(R Z5659 u117 117),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6859 u68 68) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4363,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5030 u109 109),Z1044,Z1044⟩,⟨Z2036,(R Z5714 u120 120),Z2036,Z2036⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6895,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4627 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5285 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2267 u43 43),Z5942,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3437,Z7070,Z3437,Z3437⟩⟩,⟨⟨Z550,(R (R Z4809 u76 76) u117 117),Z550,Z550⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5485 u109 109) u120 120),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),(R Z6312 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z7466 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z758,(R Z4923 u93 93),Z758,Z758⟩,⟨Z1879,Z5592,Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R (R Z6738 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z3976 u76 76),(R (R Z7849 u52 52) u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4408 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1100,Z5209,Z1100,Z1100⟩,⟨Z2071,(R Z5761 u109 109),Z2071,Z2071⟩,⟨(R u126 Z3201 126),(R Z6928 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4680 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1358 31),(R (R Z5307 u117 117) u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2360 62),(R Z6028 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3475,(R Z7163 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z621,(R Z4828 u76 76),Z621,Z621⟩,⟨Z1718,(R Z5509 u93 93),Z1718,Z1718⟩,⟨(R u82 Z2602 82),Z6452,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3763,(R Z7608 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z805 u76 76),Z4956,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1935,(R Z5613 u117 117),Z1935,Z1935⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6769 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5230 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨Z3333,(R Z6978 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R Z4736 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1450 31),(R Z5435 u109 109),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2415 63),Z6120,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R (R Z7255 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z675,(R Z4847 u76 76),Z675,Z675⟩,⟨Z1750,(R Z5530 u93 93),Z1750,Z1750⟩,⟨(R u99 Z2656 99),Z6532,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3809,(R (R Z7693 u28 28) u108 108),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1962,(R Z5640 u120 120),Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R (R Z6827 u52 52) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z293,Z4528,Z293,Z293⟩,⟨(R u20 Z1183 20),(R Z5254 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5841,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3385,(R (R Z7032 u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z476 90),(R Z4773 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5456 u109 109),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2482,Z6224,Z2482,Z2482⟩,⟨Z3635,Z7340,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5566 u93 93),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨Z2738,(R Z6692 u108 108),Z2738,Z2738⟩,⟨Z3864,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3864,Z3864⟩⟩,⟨⟨Z958,Z5000,Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5669 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6870 u68 68) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4316 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5008 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),(R Z5695 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R Z4560 u109 109),Z298,Z298⟩,⟨(R u20 Z1194 20),Z5262,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2253,(R Z5850 u120 120),Z2253,Z2253⟩,⟨Z3413,(R Z7043 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z493,(R (R Z4780 u76 76) u117 117),Z493,Z493⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5465 u109 109),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2500,Z6252,Z2500,Z2500⟩,⟨Z3665,Z7371,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4886 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R (R Z5573 u93 93) u117 117),Z1829,Z1829⟩,⟨(R Z2745 u61 61),(R Z6713 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3875,(R Z7806 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4379 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5038 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2046,(R (R Z5729 u109 109) u120 120),Z2046,Z2046⟩,⟨(R Z3119 u122 122),Z6900,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4643 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5290 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2310,(R Z5972 u68 68),Z2310,Z2310⟩,⟨Z3446,Z7095,Z3446,Z3446⟩⟩,⟨⟨Z559,(R (R Z4815 u76 76) u93 93),Z559,Z559⟩,⟨(R u1 Z1666 1),(R Z5491 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6348,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,(R Z7568 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z777,(R Z4929 u109 109),Z777,Z777⟩,⟨Z1895,(R Z5600 u109 109),Z1895,Z1895⟩,⟨Z2825,(R Z6747 u68 68),Z2825,Z2825⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1108 82),Z5216,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2081 u120 120),Z5768,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 (R u31 Z3230 31) 63),Z6940,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4696 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u95 95),(R Z5421 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2368 62),Z6052,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3509,(R Z7178 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4834 u76 76) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1731,(R Z5515 u93 93),Z1731,Z1731⟩,⟨(R Z2635 u52 52),Z6484,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,(R Z7633 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z810 u76 76),Z4964,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1948,(R Z5627 u109 109),Z1948,Z1948⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6785 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4476,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5236,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2159,(R Z5821 u109 109),Z2159,Z2159⟩,⟨Z3353,Z6986,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R Z5440 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6160,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3609,(R Z7297 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z680,(R (R Z4855 u76 76) u117 117),Z680,Z680⟩,⟨Z1757,(R Z5540 u93 93),Z1757,Z1757⟩,⟨Z2695,(R Z6568 u28 28),Z2695,Z2695⟩,⟨Z3830,(R Z7710 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z4984,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1969,(R (R Z5647 u117 117) u120 120),Z1969,Z1969⟩,⟨(R u121 Z2957 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4340 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),Z5014,(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R (R Z5702 u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6885,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4571,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z1200 20),Z5266,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2257,(R Z5860 u120 120),Z2257,Z2257⟩,⟨Z3422,Z7053,Z3422,Z3422⟩⟩,⟨⟨(R Z518 u43 43),(R Z4800 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u31 Z1614 31),(R Z5469 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2504,(R Z6280 u108 108),Z2504,Z2504⟩,⟨Z3677,(R Z7413 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z733 71),(R Z4892 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1845 99),(R (R Z5578 u93 93) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u62 Z2780 62),(R Z6725 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R Z7812 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4391 u93 93) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1078,(R Z5044 u120 120),Z1078,Z1078⟩,⟨Z2053,(R Z5739 u117 117),Z2053,Z2053⟩,⟨(R u62 Z3191 62),Z6919,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4657 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),(R (R Z5992 u28 28) u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3454,Z7107,Z3454,Z3454⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4820 u76 76) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1695 65),Z5497,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z6428,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3739,(R Z7591 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z784,(R Z4933 u117 117),Z784,Z784⟩,⟨(R Z1920 u117 117),(R Z5604 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2830 63),(R Z6756 u68 68),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4437 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1115 82),Z5220,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2093 57),Z5772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3303 126),(R Z6961 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4711 u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),(R Z5426 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2391 126),Z6080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z7200 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z653,(R Z4839 u76 76),Z653,Z653⟩,⟨Z1739,(R Z5519 u93 93),Z1739,Z1739⟩,⟨Z2644,Z6512,Z2644,Z2644⟩,⟨Z3787,(R (R Z7650 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z830 1),(R Z4969 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R Z2902 u64 64),(R (R Z6808 u28 28) u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨Z268,Z4495,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z5826 u109 109),Z2180,Z2180⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z453,(R (R Z4747 u76 76) u117 117),Z453,Z453⟩,⟨(R u62 Z1516 62),(R Z5446 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2461,Z6184,Z2461,Z2461⟩,⟨Z3615,Z7320,Z3615,Z3615⟩⟩,⟨⟨(R Z699 u94 94),(R Z4861 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,(R (R Z5548 u93 93) u120 120),Z1762,Z1762⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6660 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3854,(R Z7742 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4988 u120 120),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1974,(R Z5655 u109 109),Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4355 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,(R Z5018 u120 120),Z1027,Z1027⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨(R (R Z3092 u52 52) u64 64),Z6890,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4583,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5273 u117 117),Z1210,Z1210⟩,⟨Z2261,(R (R Z5869 u117 117) u120 120),Z2261,Z2261⟩,⟨Z3428,Z7062,Z3428,Z3428⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4805 u76 76) u109 109),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1651,(R Z5482 u109 109),Z1651,Z1651⟩,⟨(R u57 Z2509 57),Z6300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,(R Z7442 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4899 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R (R Z5584 u93 93) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2787 62),(R Z6733 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3883,(R (R Z7838 u52 52) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4400 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u18 18),(R Z5052 u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2058,(R (R Z5747 u117 117) u120 120),Z2058,Z2058⟩,⟨(R u126 Z3195 126),Z6924,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4667,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5303 u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2354 62),(R (R Z6016 u68 68) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,(R (R Z7133 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R Z4824 u76 76) u93 93),Z609,Z609⟩,⟨(R u65 Z1703 65),(R (R Z5503 u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u82 Z2596 82),(R Z6444 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3759,(R (R Z7595 u28 28) u52 52),Z3759,Z3759⟩⟩,⟨⟨Z799,Z4953,Z799,Z799⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨Z2837,(R Z6763 u68 68),Z2837,Z2837⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨Z163,Z4447,Z163,Z163⟩,⟨Z1129,(R (R Z5227 u93 93) u109 109),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R Z4723 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1433 90),Z5431,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2404 63),Z6104,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3528,(R Z7244 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z663,(R Z4844 u76 76),Z663,Z663⟩,⟨Z1744,(R Z5526 u93 93),Z1744,Z1744⟩,⟨(R u99 Z2649 99),Z6524,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3805,(R Z7665 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4974 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1957,Z5636,Z1957,Z1957⟩,⟨(R u57 Z2936 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4099⟩⟩,⟨⟨⟨Z289,Z4516,Z289,Z289⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R (R Z5833 u109 109) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3380,(R Z7023 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4770 u76 76) u93 93),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u31 Z1555 31),(R Z5451 u120 120),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2475 u64 64),Z6212,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3619,Z7335,Z3619,Z3619⟩⟩,⟨⟨(R Z704 u94 94),(R Z4866 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 Z1794 99),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6676 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3861,(R Z7754 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z924 20),(R Z4994 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1981 7),(R Z5660 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6860 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5032 u109 109) u117 117),Z1046,Z1046⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨Z3102,Z6896,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z325 71),(R Z4631 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5286 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2268,(R Z5956 u68 68),Z2268,Z2268⟩,⟨Z3439,Z7074,Z3439,Z3439⟩⟩,⟨⟨Z551,(R (R Z4810 u76 76) u120 120),Z551,Z551⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5486 u109 109),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2525 57),Z6328,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3715,(R Z7479 u108 108),Z3715,Z3715⟩⟩,⟨⟨Z770,Z4924,Z770,Z770⟩,⟨Z1885,Z5593,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6740 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3991 u76 76),(R (R Z7851 u52 52) u108 108),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4411 u93 93) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u18 18),Z5210,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2077 u120 120),(R Z5762 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),Z6929,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4683 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z5308 u117 117),Z1369,Z1369⟩,⟨(R u62 Z2362 62),Z6032,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3500,(R (R Z7168 u52 52) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z623,(R (R Z4830 u76 76) u109 109),Z623,Z623⟩,⟨Z1723,(R Z5510 u93 93),Z1723,Z1723⟩,⟨(R u82 Z2605 82),(R Z6456 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3775,(R Z7610 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R Z806 u76 76),(R Z4958 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1937,(R Z5614 u120 120),Z1937,Z1937⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6771 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4459 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,(R Z5786 u120 120),Z2141,Z2141⟩,⟨Z3335,Z6979,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4737 u76 76) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z5436,Z1455,Z1455⟩,⟨(R u63 Z2417 63),Z6124,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3550,(R Z7283 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z676,(R Z4849 u76 76),Z676,Z676⟩,⟨Z1752,(R Z5535 u93 93),Z1752,Z1752⟩,⟨(R u99 Z2658 99),(R Z6548 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3823,(R (R Z7695 u28 28) u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,Z5641,Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6829 u28 28) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨Z294,Z4532,Z294,Z294⟩,⟨(R u20 Z1187 20),Z5256,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5843 u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3386,Z7037,Z3386,Z3386⟩⟩,⟨⟨(R u90 Z483 90),(R Z4774 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5457,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2488,Z6232,Z2488,Z2488⟩,⟨Z3637,(R Z7343 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5567 u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R Z2740 u61 61),(R Z6700 u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3866,(R (R Z7766 u28 28) u52 52),Z3866,Z3866⟩⟩,⟨⟨Z961,(R Z5004 u109 109),Z961,Z961⟩,⟨(R u7 Z1993 7),Z5670,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R (R Z6872 u52 52) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4244 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R Z5009 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2013 71),Z5696,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R (R Z6880 u68 68) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4561,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1195 20),Z5263,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2254,(R Z5853 u117 117),Z2254,Z2254⟩,⟨Z3415,Z7048,Z3415,Z3415⟩⟩,⟨⟨Z514,(R (R Z4781 u76 76) u120 120),Z514,Z514⟩,⟨(R u31 Z1574 31),Z5466,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2501 u108 108),(R Z6256 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3668,(R Z7375 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4887 u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1831,(R (R Z5574 u93 93) u120 120),Z1831,Z1831⟩,⟨Z2772,(R Z6715 u68 68),Z2772,Z2772⟩,⟨Z3876,(R Z7808 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4380 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5039 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2047,(R Z5730 u109 109),Z2047,Z2047⟩,⟨(R (R Z3120 u108 108) u122 122),Z6901,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4644 u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5292,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2313,(R Z5980 u68 68),Z2313,Z2313⟩,⟨Z3447,(R Z7097 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z561,(R (R Z4816 u76 76) u93 93),Z561,Z561⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5492,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7572,Z3735,Z3735⟩⟩,⟨⟨Z779,Z4930,Z779,Z779⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨Z2826,(R Z6749 u68 68),Z2826,Z2826⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4424,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1109 82),Z5217,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2082 u120 120),Z5769,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6941,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4699 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u95 95),(R (R Z5423 u93 93) u109 109),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3510,(R Z7192 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4835 u76 76) u120 120),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,(R Z5516 u93 93),Z1734,Z1734⟩,⟨Z2640,(R Z6488 u52 52),Z2640,Z2640⟩,⟨Z3783,(R Z7641 u52 52),Z3783,Z3783⟩⟩,⟨⟨Z811,(R Z4966 u93 93),Z811,Z811⟩,⟨Z1949,(R (R Z5628 u109 109) u117 117),Z1949,Z1949⟩,⟨Z2888,(R Z6788 u68 68),Z2888,Z2888⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4487,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,(R Z5823 u109 109),Z2161,Z2161⟩,⟨Z3355,(R Z6990 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4743 u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),Z5441,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2454,Z6168,Z2454,Z2454⟩,⟨Z3610,Z7299,Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R Z4856 u76 76) u120 120),Z683,Z683⟩,⟨Z1759,(R (R Z5543 u93 93) u109 109),Z1759,Z1759⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3831,(R Z7723 u108 108),Z3831,Z3831⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4985,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1971,(R Z5648 u117 117),Z1971,Z1971⟩,⟨(R u121 Z2958 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4343,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5015,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5705 u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3059 121),Z6886,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4575 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1201 20),(R Z5269 u109 109),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2258,(R (R Z5863 u117 117) u120 120),Z2258,Z2258⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨(R Z519 u43 43),(R Z4801 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5470 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2505 u108 108),Z6284,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3689,Z7418,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4895 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1847 99),(R Z5579 u93 93),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u62 Z2781 62),(R (R Z6729 u52 52) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,(R (R Z7813 u52 52) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4392 u93 93) u109 109),Z35,Z35⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨Z2054,(R Z5740 u120 120),Z2054,Z2054⟩,⟨(R u62 Z3192 62),Z6920,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4659 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5299 u117 117),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2320 u61 61),(R Z6000 u68 68),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z4821 u76 76) u93 93),Z599,Z599⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5499 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6432,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3741,(R Z7592 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z788,(R Z4934 u120 120),Z788,Z788⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5605 u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 Z2833 63),(R Z6759 u68 68),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4439 u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1118,(R Z5222 u93 93),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R Z5775 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),Z6965,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4712 u117 117) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),(R (R Z5427 u93 93) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2393 126),Z6084,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z654,(R (R Z4841 u76 76) u109 109),Z654,Z654⟩,⟨Z1740,(R Z5522 u93 93),Z1740,Z1740⟩,⟨(R u99 Z2645 99),Z6513,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3789,(R Z7651 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4971 u93 93) u109 109),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1954,Z5633,Z1954,Z1954⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6810 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨Z269,(R Z4500 u117 117),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5242,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5828 u109 109) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3375,(R (R Z6999 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4748 u76 76) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1520 62),Z5447,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,Z6188,Z2463,Z2463⟩,⟨Z3616,(R Z7322 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z701 u94 94),(R Z4862 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,(R Z5549 u93 93),Z1763,Z1763⟩,⟨(R (R Z2715 u84 84) u120 120),Z6664,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3858,(R Z7743 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4989,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z6857 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4356 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z5019,Z1030,Z1030⟩,⟨Z2032,Z5712,Z2032,Z2032⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4623 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5274 u120 120),Z1222,Z1222⟩,⟨Z2262,(R Z5874 u68 68),Z2262,Z2262⟩,⟨Z3430,Z7063,Z3430,Z3430⟩⟩,⟨⟨Z547,(R Z4806 u76 76),Z547,Z547⟩,⟨Z1652,(R Z5483 u109 109),Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z6304,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R (R Z7449 u28 28) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4901 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1873,Z5588,Z1873,Z1873⟩,⟨(R u62 Z2789 62),(R Z6735 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3884,(R (R Z7844 u52 52) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4403 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u18 18),(R Z5054 u120 120),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2061,(R Z5748 u117 117),Z2061,Z2061⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4675,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5304 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),(R Z6020 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3471,(R Z7150 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z618,(R Z4826 u76 76),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5504 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,Z6445,Z2598,Z2598⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z800,Z4954,Z800,Z800⟩,⟨Z1928,Z5611,Z1928,Z1928⟩,⟨(R u63 Z2839 63),(R Z6764 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨Z194,Z4451,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5228 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5780 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,Z6974,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R Z4724 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5432,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2409 63),Z6108,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3531,(R Z7246 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z667,(R (R Z4845 u76 76) u117 117),Z667,Z667⟩,⟨Z1746,(R (R Z5528 u93 93) u117 117),Z1746,Z1746⟩,⟨(R u99 Z2651 99),(R Z6525 u52 52),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3806,(R (R Z7683 u52 52) u108 108),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4975 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,Z5638,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6821 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4100⟩⟩,⟨⟨⟨Z291,(R Z4523 u109 109),Z291,Z291⟩,⟨(R Z1177 u95 95),Z5247,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5835 u109 109) u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R u90 Z472 90),(R Z4771 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5452,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2477 u64 64),Z6216,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3620,Z7338,Z3620,Z3620⟩⟩,⟨⟨Z705,(R (R Z4876 u76 76) u109 109),Z705,Z705⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2729,Z6680,Z2729,Z2729⟩,⟨Z3862,(R (R Z7757 u28 28) u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u20 Z926 20),Z4995,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1986 7),Z5661,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6861 u52 52) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4371 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R (R Z5033 u109 109) u120 120),Z1047,Z1047⟩,⟨Z2042,(R Z5725 u109 109),Z2042,Z2042⟩,⟨Z3106,(R Z6897 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4635 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5287 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2297,(R Z5960 u68 68),Z2297,Z2297⟩,⟨Z3441,Z7077,Z3441,Z3441⟩⟩,⟨⟨Z553,(R Z4811 u76 76),Z553,Z553⟩,⟨(R (R Z1656 u94 94) u95 95),Z5488,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u121 Z2535 121),Z6332,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,(R Z7481 u52 52),Z3725,Z3725⟩⟩,⟨⟨Z771,Z4925,Z771,Z771⟩,⟨Z1888,(R Z5594 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z6743 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4412 u93 93) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1102 u18 18),Z5212,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2078,(R (R Z5764 u109 109) u117 117),Z2078,Z2078⟩,⟨(R u126 Z3207 126),Z6931,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4684 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R Z5310 u120 120),Z1370,Z1370⟩,⟨(R u62 Z2364 62),Z6036,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3501,(R Z7172 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4831 u76 76),Z625,Z625⟩,⟨Z1724,(R Z5511 u93 93),Z1724,Z1724⟩,⟨(R Z2607 u122 122),Z6472,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3776,(R Z7623 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R Z807 u76 76),Z4959,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1939,Z5615,Z1939,Z1939⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6773 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5232 u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z5817 u109 109),Z2145,Z2145⟩,⟨Z3337,(R Z6980 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R Z4738 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1458 31),Z5437,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2423 u43 43),Z6128,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,(R (R Z7288 u52 52) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z677,(R (R Z4851 u76 76) u109 109),Z677,Z677⟩,⟨Z1753,(R Z5536 u93 93),Z1753,Z1753⟩,⟨(R u99 Z2659 99),(R Z6560 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3827,(R Z7696 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z856 65),Z4980,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1965,(R Z5643 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2954 121),(R Z6831 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z295,Z4535,Z295,Z295⟩,⟨(R u20 Z1189 20),Z5258,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5844 u120 120),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3388,Z7038,Z3388,Z3388⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4776 u76 76) u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5458,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2489,Z6236,Z2489,Z2489⟩,⟨Z3641,(R Z7356 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4881 u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5568 u93 93) u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R Z2741 u61 61),(R Z6704 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3868,(R (R Z7768 u28 28) u52 52),Z3868,Z3868⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5005,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R (R Z6874 u68 68) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31357 ok31357)
