import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126458467762266) (lf 90117) (lf 90117)) (node (lf 4362477613) (lf 12752191558) (lf 4362477613) (lf 4362477613)) (lf 7047274597) (lf 126450682740760)) (node (node (lf 81000834017446539126980612) (lf 104462732296200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 117111478853765) (lf 25636552814) (lf 7822284264148849655836)) (node (node (lf 84023517438318590189256710) (lf 738675003700232212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449731147) (lf 3522881) (lf 14630469676)) (node (node (lf 1335331) (lf 828753601639006240) (lf 1335331) (lf 1335331)) (lf 66526426767385) (lf 3416479) (lf 900825485704495168))) (node (node (node (lf 1335443) (lf 630578721601978376) (lf 1335443) (lf 1335443)) (node (lf 1396180759362289702) (lf 12751536198) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 131407076245678) (lf 981901273039798296)) (node (node (lf 1695889) (lf 675616911396077580) (lf 1695889) (lf 1695889)) (lf 44535120453701) (lf 3162383) (lf 954848889621086236)) (node (node (lf 10330573015638421438472) (lf 101166210138132) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1728595) (lf 3178833) (lf 622646)) (node (node (lf 1368103) (lf 8191102056431446442020) (lf 1368103) (lf 1368103)) (lf 122610245001371) (lf 126452897726488) (lf 105560230625344))) (node (node (node (lf 13221568645) (lf 5903651732698609958920) (lf 13221568645) (lf 13221568645)) (node (lf 12886466734) (lf 972891875701358672) (lf 12886466734) (lf 12886466734)) (lf 1859763) (lf 16643981336)) (node (node (lf 3288473609) (lf 675616916899020812) (lf 3288473609) (lf 3288473609)) (lf 57730333810761) (lf 3244315) (lf 442412)) (node (node (lf 88521223397517) (lf 855771900197208086) (lf 88521223397517) (lf 88521223397517)) (lf 119311307530437) (lf 3490139) (lf 126450683117622)) (node (node (lf 1333122667527847972) (lf 855780697364103206) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 122610177982670) (lf 14362402902) (lf 14362001484))) (node (node (node (lf 900799099506311300) (lf 7969741112153366380552) (lf 900799099506311300) (lf 900799099506311300)) (lf 1597507) (lf 16712130775) (lf 85767007682588)) (node (node (lf 1543675923) (lf 7969732107153134878732) (lf 1543675923) (lf 1543675923)) (lf 99740291179273090748661770) (lf 3359031) (lf 109956263641132)) (node (node (lf 12819095707) (lf 82470351978518) (lf 12819095707) (lf 12819095707)) (lf 1108007568621101266) (lf 3342703) (lf 14362001466)) (node (node (lf 3288719399) (lf 7969876236634862157862) (lf 3288719399) (lf 3288719399)) (lf 13134604255219358924836) (lf 85768618082328) (lf 8486484175180238897236)))) (node (node (node (node (lf 548883) (lf 1117012562409193562) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 122058139484230) (lf 1466419) (lf 1466419)) (lf 7047258185) (lf 6711361560)) (node (node (lf 79174300680324) (lf 882780300735184904) (lf 79174300680324) (lf 79174300680324)) (lf 954873085387358340) (lf 3260675) (lf 7896107269240841109532)) (node (node (lf 117658348609670) (lf 84667093172244) (lf 117658348609670) (lf 117658348609670)) (lf 14027448523) (lf 3227973) (lf 819244)) (node (node (lf 11476967587) (lf 855780696961450016) (lf 11476967587) (lf 11476967587)) (lf 136903762043081) (lf 3539325) (lf 7896161332227578953792))) (node (node (node (lf 872488965) (lf 882780298318872584) (lf 872488965) (lf 872488965)) (node (lf 16644571321) (lf 122058542219358) (lf 16644571321) (lf 16644571321)) (lf 15973613744) (lf 116555346771992)) (node (node (lf 1433735) (lf 747674506507747340) (lf 1433735) (lf 1433735)) (lf 48933703852103) (lf 3178773) (lf 119857237147676)) (node (node (lf 120407194837147) (lf 122058542137364) (lf 120407194837147) (lf 120407194837147)) (lf 14698586323) (lf 3342673) (lf 1117009263874179126)) (node (node (lf 126455045701766) (lf 828759099465662500) (lf 126455045701766) (lf 126455045701766)) (lf 6241869909) (lf 360459) (lf 8486457146985404858440))) (node (node (node (lf 73735) (lf 7969714090555602108424) (lf 73735) (lf 73735)) (lf 12819218590) (lf 958565) (lf 85765799641116)) (node (node (lf 5436219409) (lf 855768600991186956) (lf 5436219409) (lf 5436219409)) (lf 119311039013061) (lf 3211553) (lf 5100748844)) (node (node (lf 1302559) (lf 738672809240461334) (lf 1302559) (lf 1302559)) (lf 14295908548) (lf 3375461) (lf 981890277923356730)) (node (node (lf 90068884478223274941366282) (lf 101166210400294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122609909481630) (lf 819211) (lf 1117012562409111628))) (node (node (node (lf 106507) (lf 828759097586614280) (lf 106507) (lf 106507)) (lf 13624713411) (lf 13872496543863466164312) (lf 85768618295324)) (node (node (lf 12013723795) (lf 747674510937079820) (lf 12013723795) (lf 12013723795)) (lf 119860593516682) (lf 3522871) (lf 1117002666804314156)) (node (node (lf 14966841503) (lf 6051252716781923729434) (lf 14966841503) (lf 14966841503)) (lf 1108007568621101206) (lf 3539315) (lf 1035947767908483130)) (node (node (lf 11879702699) (lf 8191327237512327004198) (lf 11879702699) (lf 11879702699)) (lf 57731273252903) (lf 109955994976280) (lf 14227947604)))) (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 999917876880851032) (lf 1466531) (lf 1466531)) (lf 1630363545429098538) (lf 963875879145439256)) (node (node (lf 385041) (lf 74773770584072) (lf 385041) (lf 385041)) (lf 47834058006599) (lf 3211529) (lf 981870486714155036)) (node (node (lf 18143619768329) (lf 747685501624123412) (lf 18143619768329) (lf 18143619768329)) (lf 16040714443) (lf 3227975) (lf 136347495727148)) (node (node (lf 12013854883) (lf 104464342908960) (lf 12013854883) (lf 12013854883)) (lf 1117012018962530504) (lf 3441023) (lf 119859653066816))) (node (node (node (lf 1409392645) (lf 74773770174472) (lf 1409392645) (lf 1409392645)) (node (lf 1414162721943142426) (lf 7969930296323065118788) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 974899) (lf 117654858416152)) (node (node (lf 1695919) (lf 882782497342128140) (lf 1695919) (lf 1695919)) (lf 48933166964745) (lf 3211543) (lf 10469802012)) (node (node (lf 981871590655615114) (lf 6979895316) (lf 981871590655615114) (lf 981871590655615114)) (lf 14698569923) (lf 3490133) (lf 14630469686)) (node (node (lf 7046750245) (lf 101166076461092) (lf 7046750245) (lf 7046750245)) (lf 6241820701) (lf 1138746) (lf 126457259802696))) (node (node (node (lf 1122439) (lf 6493992579054663139336) (lf 1122439) (lf 1122439)) (lf 106115691389105) (lf 8121147495) (lf 954848888547016732)) (node (node (lf 14026940557) (lf 6051252709085342334988) (lf 14026940557) (lf 14026940557)) (lf 118761216090308) (lf 3424553) (lf 6711361580)) (node (node (lf 2080595991) (lf 8191102048734865047574) (lf 2080595991) (lf 2080595991)) (lf 52232775720983) (lf 3506533) (lf 954873077803057210)) (node (node (lf 26941055131685) (lf 999900283486847014) (lf 26941055131685) (lf 26941055131685)) (lf 6778806307) (lf 16644104312) (lf 16643981388))) (node (node (node (lf 1155211) (lf 101164197134344) (lf 1155211) (lf 1155211)) (lf 46734412161093) (lf 136905775325369) (lf 85767007715356)) (node (node (lf 46731190542357) (lf 7969786150348663422988) (lf 46731190542357) (lf 46731190542357)) (lf 42336231399437) (lf 3473723) (lf 963886874261880876)) (node (node (lf 10625473221738958618640) (lf 720660607472500762) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 66526426882133) (lf 3424633) (lf 868410)) (node (node (lf 11745452199) (lf 104465954062378) (lf 11745452199) (lf 11745452199)) (lf 135805726941351) (lf 360472) (lf 981902373222563926)))) (node (node (node (node (lf 1335431) (lf 91267317694502) (lf 1335431) (lf 1335431)) (node (lf 1507506) (lf 972885284402954308) (lf 1507506) (lf 1507506)) (lf 7449927727) (lf 963880277192015896)) (node (node (lf 1187979) (lf 936823496263729160) (lf 1187979) (lf 1187979)) (lf 98531217821732469624815622) (lf 3195149) (lf 1116978477548535836)) (node (node (lf 48930482233365) (lf 936836688792256532) (lf 48930482233365) (lf 48930482233365)) (lf 12396576851988690042896) (lf 3162443) (lf 981890277923356726)) (node (node (lf 1351717) (lf 999887085186564128) (lf 1351717) (lf 1351717)) (lf 52233044189211) (lf 9060139032) (lf 12885721152))) (node (node (node (lf 4630683653) (lf 675614715594063880) (lf 4630683653) (lf 4630683653)) (node (lf 4362575917) (lf 999913472794427462) (lf 4362575917) (lf 4362575917)) (lf 2023651) (lf 119853881704472)) (node (node (lf 2214731789) (lf 972854491231715340) (lf 2214731789) (lf 2214731789)) (lf 44535120437257) (lf 3424537) (lf 1116978477548732444)) (node (node (lf 18143888236565) (lf 6272586621870053474326) (lf 18143888236565) (lf 18143888236565)) (lf 102762974726248130400632900) (lf 3178841) (lf 819254)) (node (node (lf 3288637449) (lf 8191327236412815376420) (lf 3288637449) (lf 3288637449)) (lf 6376054863) (lf 109960223293512) (lf 1117002666804543560))) (node (node (node (lf 4899151881) (lf 738665112659066888) (lf 4899151881) (lf 4899151881)) (lf 106115624272048) (lf 974903) (lf 1035913683047645212)) (node (node (lf 11879587985) (lf 720652910891106316) (lf 11879587985) (lf 11879587985)) (lf 972891882211803272) (lf 3326251) (lf 900825483422728236)) (node (node (lf 10805829783) (lf 999903580947988502) (lf 10805829783) (lf 10805829783)) (lf 52232641372183) (lf 3457383) (lf 6711509050)) (node (node (lf 11068316686594672508964) (lf 104464745283622) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 57731139018789) (lf 85767007469592) (lf 963886875604074580))) (node (node (node (lf 1155085) (lf 104462732017672) (lf 1155085) (lf 1155085)) (lf 55531042021381) (lf 16711876792) (lf 85768618328092)) (node (node (lf 1237015) (lf 747680004065902612) (lf 1237015) (lf 1237015)) (lf 6376005711) (lf 3375425) (lf 1117009263874179116)) (node (node (lf 88521290514576) (lf 828753601236353050) (lf 88521290514576) (lf 88521290514576)) (lf 66526426882073) (lf 3187075) (lf 136347495727162)) (node (node (lf 16040452263) (lf 7969876242132420296752) (lf 16040452263) (lf 16040452263)) (lf 135255434215590) (lf 109955995058200) (lf 136353804124246))))) (node (node (node (node (node (lf 155653) (lf 14630600794) (lf 155653) (lf 155653)) (node (lf 12953460911) (lf 114361961480272) (lf 12953460911) (lf 12953460911)) (lf 8121032807) (lf 136347495350296)) (node (node (lf 81000834017453136196747268) (lf 882780298453483528) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 116561655931074) (lf 25636552798) (lf 8043645193033766928412)) (node (node (lf 86871553228934) (lf 747682203089190932) (lf 86871553228934) (lf 86871553228934)) (lf 6375989319) (lf 3547567) (lf 119853479051308)) (node (node (lf 2885984291) (lf 855775199403229216) (lf 2885984291) (lf 2885984291)) (lf 12691760790363645214744) (lf 3441021) (lf 981890277923455040))) (node (node (node (lf 1597587) (lf 693629111150739464) (lf 1597587) (lf 1597587)) (node (lf 1396180759362289686) (lf 114361960824912) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1958097) (lf 14227767320)) (node (node (lf 1302667) (lf 693631310173995020) (lf 1302667) (lf 1302667)) (lf 48933166964805) (lf 3211535) (lf 8043744272225569259548)) (node (node (lf 1269787) (lf 104464745021460) (lf 1269787) (lf 1269787)) (lf 5839167571) (lf 3211601) (lf 6711509046)) (node (node (lf 6912663591) (lf 747687705076613156) (lf 6912663591) (lf 6912663591)) (lf 122060489244874) (lf 10470121500) (lf 13422395464))) (node (node (node (lf 11074117765) (lf 693629114103578632) (lf 11074117765) (lf 11074117765)) (node (lf 12886466718) (lf 999913473465630800) (lf 12886466718) (lf 12886466718)) (lf 1728691) (lf 126450683117592)) (node (node (lf 5435957257) (lf 6051225687487578062860) (lf 5435957257) (lf 5435957257)) (lf 48933703852041) (lf 3277083) (lf 6711328812)) (node (node (lf 10738704538) (lf 7969714098252183502870) (lf 10738704538) (lf 10738704538)) (lf 118761551708356) (lf 3211615) (lf 7114358838)) (node (node (lf 1333122667527847944) (lf 792724800862027814) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 1004422578034032798) (lf 1035945571099918422) (lf 14630469708))) (node (node (node (lf 109960357789828) (lf 8191102041038283653128) (lf 109960357789828) (lf 109960357789828)) (lf 4765294659) (lf 16577781975) (lf 954848888547098652)) (node (node (lf 1812111379) (lf 738667311682322444) (lf 1812111379) (lf 1812111379)) (lf 99740291233317385788735498) (lf 3408183) (lf 954873077803057196)) (node (node (lf 14966579355) (lf 936831192845123606) (lf 14966579355) (lf 14966579355)) (lf 999917878962176150) (lf 3482023) (lf 1117010363385823290)) (node (node (lf 7449485359) (lf 936839987327451174) (lf 7449485359) (lf 7449485359)) (lf 1892455) (lf 85769020735512) (lf 981901274113589332)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 12348883014) (lf 3959873587) (lf 3959873587)) (lf 8121032777) (lf 136347495383064)) (node (node (lf 85771571798154) (lf 936823494653034504) (lf 85771571798154) (lf 85771571798154)) (lf 116561454579844) (lf 3547567) (lf 109961632350236)) (node (node (lf 18143619768341) (lf 936833390257324052) (lf 18143619768341) (lf 18143619768341)) (lf 14966989007) (lf 3342661) (lf 16643981356)) (node (node (lf 12013838499) (lf 101165808025632) (lf 12013838499) (lf 12013838499)) (lf 136903762026697) (lf 3359103) (lf 8043735284817523802176))) (node (node (node (lf 1409359877) (lf 74771488473096) (lf 1409359877) (lf 1409359877)) (node (lf 1414163272303001642) (lf 936856480001867844) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 958547) (lf 1117009263874179096)) (node (node (lf 1695879) (lf 765688905285664780) (lf 1695879) (lf 1695879)) (lf 57729796874311) (lf 3195157) (lf 981870487385358364)) (node (node (lf 120407060603027) (lf 12751536148) (lf 120407060603027) (lf 120407060603027)) (lf 14295916739) (lf 3375445) (lf 981902372551442486)) (node (node (lf 126455515504774) (lf 855780697229885476) (lf 126455515504774) (lf 126455515504774)) (lf 6241869901) (lf 1138732) (lf 117661166649416))) (node (node (node (lf 188423) (lf 8191075019440519381000) (lf 188423) (lf 188423)) (lf 1581121) (lf 958549) (lf 864776894657429532)) (node (node (lf 9731940489) (lf 693631313126834188) (lf 9731940489) (lf 9731940489)) (lf 114912455598217) (lf 3244321) (lf 116553870164012)) (node (node (lf 2214846491) (lf 828753600967917590) (lf 2214846491) (lf 2214846491)) (lf 14497259716) (lf 3391845) (lf 12885426234)) (node (node (lf 95668988559498) (lf 909828290939273254) (lf 95668988559498) (lf 95668988559498)) (lf 1004422578034032798) (lf 15436144742) (lf 819276))) (node (node (node (lf 221195) (lf 855780695350837256) (lf 221195) (lf 221195)) (lf 14161584323) (lf 1693419988264583272) (lf 1116978477548355612)) (node (node (lf 14161207443) (lf 855777397084340236) (lf 14161207443) (lf 14161207443)) (lf 119860392116362) (lf 3359035) (lf 119852807847980)) (node (node (lf 1318945) (lf 6125039693076896153626) (lf 1318945) (lf 1318945)) (lf 1108007568553951382) (lf 3252619) (lf 1117012562409111610)) (node (node (lf 11879702695) (lf 972868785957175334) (lf 11879702695) (lf 11879702695)) (lf 108203214782563847118798886) (lf 116553870049304) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 16643981418) (lf 1335429) (lf 1335429)) (node (lf 1466515) (lf 122058139566174) (lf 1466515) (lf 1466515)) (lf 1630361895557480490) (lf 12885426200)) (node (node (lf 647185) (lf 909801898499457032) (lf 647185) (lf 647185)) (lf 56630687899719) (lf 3227913) (lf 10469605404)) (node (node (lf 48930482233367) (lf 765699900402040852) (lf 48930482233367) (lf 48930482233367)) (lf 16040845519) (lf 3260743) (lf 119852807700534)) (node (node (lf 15235080355) (lf 7674728328156437577760) (lf 15235080355) (lf 15235080355)) (lf 136354006221000) (lf 3473791) (lf 981890278594658368))) (node (node (node (lf 2483134469) (lf 5903633718300100444168) (lf 2483134469) (lf 2483134469)) (node (lf 4362575931) (lf 936856481612562500) (lf 4362575931) (lf 4362575931)) (lf 811091) (lf 14630469656)) (node (node (lf 7600842271574581133446) (lf 76970511728652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 57729259986953) (lf 3227927) (lf 126454307012636)) (node (node (lf 981870491076804746) (lf 936859778536783892) (lf 981870491076804746) (lf 981870491076804746)) (lf 14698569875) (lf 3539285) (lf 119853479051318)) (node (node (lf 3288653833) (lf 882809991575666724) (lf 3288653833) (lf 3288653833)) (lf 6241755165) (lf 109960223096904) (lf 13422641224))) (node (node (node (lf 1237127) (lf 828752500516749320) (lf 1237127) (lf 1237127)) (lf 106115691389089) (lf 8121147447) (lf 963856087935975452)) (node (node (lf 10805715081) (lf 6125039685380314759180) (lf 10805715081) (lf 10805715081)) (lf 114362699776136) (lf 3522857) (lf 126450682773548)) (node (node (lf 6375596059) (lf 765694407004733462) (lf 6375596059) (lf 6375596059)) (lf 48934106488855) (lf 3539301) (lf 13422362682)) (node (node (lf 26941055131661) (lf 101166210678822) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 9329000548) (lf 126450683117644))) (node (node (node (lf 1269899) (lf 999900281473581064) (lf 1269899) (lf 1269899)) (lf 55530505183301) (lf 16712122584) (lf 954848888547131420)) (node (node (lf 10182728842672787832836) (lf 104465953816588) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 44535388872717) (lf 3506491) (lf 981901273039798316)) (node (node (lf 10625612834976808763408) (lf 7674566195271317061658) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 48934106603545) (lf 3449251) (lf 16643981370)) (node (node (lf 12819226795) (lf 104465954111536) (lf 12819226795) (lf 12819226795)) (lf 135255904018658) (lf 6711246872) (lf 9150566962934502342742)))) (node (node (node (node (lf 1597575) (lf 630578715964833800) (lf 1597575) (lf 1597575)) (node (lf 1458340) (lf 107764891058244) (lf 1458340) (lf 1458340)) (lf 13503516619794991923246) (lf 13422362648)) (node (node (lf 1187975) (lf 8191327221019652587528) (lf 1187975) (lf 1187975)) (lf 98531217821735768226848774) (lf 3244301) (lf 7896161312436369653788)) (node (node (lf 48929945329673) (lf 972865486348091412) (lf 48929945329673) (lf 48929945329673)) (lf 1513254010252492816) (lf 3195211) (lf 12885426230)) (node (node (lf 3020201989) (lf 6494001601647080685604) (lf 3020201989) (lf 3020201989)) (lf 52232909840411) (lf 109960223064088) (lf 126456722931776))) (node (node (node (lf 4630814725) (lf 7969669054559328321544) (lf 4630814725) (lf 4630814725)) (node (lf 4362575901) (lf 114356189265990) (lf 4362575901) (lf 4362575901)) (lf 2023635) (lf 1117012562409111576)) (node (node (lf 3288473613) (lf 999876089398591500) (lf 3288473613) (lf 3288473613)) (lf 57730333745221) (lf 3522841) (lf 9150620974244193681436)) (node (node (lf 18143888236557) (lf 855768601662275606) (lf 18143888236557) (lf 18143888236557)) (lf 102762974726248130400632852) (lf 3227993) (lf 15435874358)) (node (node (lf 7046832165) (lf 972867686445547556) (lf 7046832165) (lf 7046832165)) (lf 12913148743045081579550) (lf 9060515916) (lf 9150620998433449492552))) (node (node (node (lf 79791760533807327459983364) (lf 6494001586253917896712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106115624272032) (lf 7986798647) (lf 85769020866588)) (node (node (lf 14027071633) (lf 7674566187574735667212) (lf 14027071633) (lf 14027071633)) (lf 1663051) (lf 3391789) (lf 981890277923356716)) (node (node (lf 12819112095) (lf 104463671820310) (lf 12819112095) (lf 12819112095)) (lf 103367511432038939215151126) (lf 3457387) (lf 14227767354)) (node (node (lf 11068316686594672459788) (lf 936853187238428710) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 13134604255219359170628) (lf 954848888546885656) (lf 9150548947436481200212))) (node (node (node (lf 42334217805837) (lf 936853185225162760) (lf 42334217805837) (lf 42334217805837)) (lf 97926090784102505085681668) (lf 958557) (lf 1035913683047759900)) (node (node (lf 47832447000599) (lf 104463671148564) (lf 47832447000599) (lf 47832447000599)) (lf 7449747535) (lf 3408193) (lf 981902372551442476)) (node (node (lf 105563922088092) (lf 999903581216423962) (lf 105563922088092) (lf 105563922088092)) (lf 66526426865737) (lf 3219847) (lf 900825483691229248)) (node (node (lf 16040583343) (lf 7969930285327948841008) (lf 16040583343) (lf 16040583343)) (lf 135255904018598) (lf 119852807667736) (lf 117654858530902))))) (node (node (node (node (node (lf 548869) (lf 136354072559706) (lf 548869) (lf 548869)) (node (lf 12953460881) (lf 118760007991384) (lf 12953460881) (lf 12953460881)) (lf 7047274569) (lf 109955995090968)) (node (node (lf 702640716170477700) (lf 7674728314962298044424) (lf 702640716170477700) (lf 702640716170477700)) (lf 954873085387358340) (lf 3195139) (lf 864776897476165660)) (node (node (lf 963857191810515078) (lf 765696601867108372) (lf 963857191810515078) (lf 963857191810515078)) (lf 7449731143) (lf 3178821) (lf 1035947767908483116)) (node (node (lf 6644129827) (lf 747685503771656224) (lf 6644129827) (lf 6644129827)) (lf 119311441764553) (lf 3473789) (lf 12885524544))) (node (node (node (lf 1597603) (lf 720650709317615624) (lf 1597603) (lf 1597603)) (node (lf 1396180759362191382) (lf 999917877283504216) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 16040730801) (lf 116554944118808)) (node (node (lf 1695883) (lf 720652908340871180) (lf 1695883) (lf 1695883)) (lf 57729259987013) (lf 3244303) (lf 117658213859356)) (node (node (lf 50031738724379) (lf 12752191508) (lf 50031738724379) (lf 50031738724379)) (lf 6107619411) (lf 3244369) (lf 981901273039798326)) (node (node (lf 127005338427555) (lf 855777398694952996) (lf 127005338427555) (lf 127005338427555)) (lf 122060489244826) (lf 85771235967004) (lf 1035937872303718472))) (node (node (node (lf 13221601413) (lf 693629116385280008) (lf 13221601413) (lf 13221601413)) (node (lf 105565935485086) (lf 999917871512141912) (lf 105565935485086) (lf 105565935485086)) (lf 135255098540210) (lf 136347495727128)) (node (node (lf 3288604689) (lf 6125012663782550487052) (lf 3288604689) (lf 3288604689)) (lf 57729796874249) (lf 3326235) (lf 136347495350316)) (node (node (lf 10537353356) (lf 8191075027137100775446) (lf 10537353356) (lf 10537353356)) (lf 14497259730) (lf 3318163) (lf 136347495727158)) (node (node (lf 58826892337187) (lf 104465954029606) (lf 58826892337187) (lf 58826892337187)) (lf 122610177982622) (lf 119856096428122) (lf 119853479051340))) (node (node (node (lf 109960827576454) (lf 747672311913824264) (lf 109960827576454) (lf 109960827576454)) (lf 5033730115) (lf 136356019618006) (lf 981870486713974812)) (node (node (lf 1812127763) (lf 828753600296828940) (lf 1812127763) (lf 1812127763)) (lf 981897982089117834) (lf 3424567) (lf 963880277192015916)) (node (node (lf 12819095703) (lf 972859989864153110) (lf 12819095703) (lf 12819095703)) (lf 9076798002144061571222) (lf 3359091) (lf 14630469690)) (node (node (lf 7449468971) (lf 999890383050162214) (lf 7449468971) (lf 7449468971)) (lf 61029942616135) (lf 1116978477548142616) (lf 14227898452)))) (node (node (node (node (lf 1106053) (lf 868452) (lf 1106053) (lf 1106053)) (node (lf 3691405347) (lf 130854232637510) (lf 3691405347) (lf 3691405347)) (lf 61030076801067) (lf 900825483422728216)) (node (node (lf 85771370446980) (lf 972852292208869384) (lf 85771370446980) (lf 85771370446980)) (lf 116561655931012) (lf 3383707) (lf 900805694495195164)) (node (node (lf 13745439023113) (lf 972862187813158932) (lf 13745439023113) (lf 13745439023113)) (lf 16040730831) (lf 3162439) (lf 126450683117612)) (node (node (lf 15235063971) (lf 972881983854805024) (lf 15235063971) (lf 15235063971)) (lf 119311374647496) (lf 3383707) (lf 116561118134336))) (node (node (node (lf 2483101701) (lf 972852292208459784) (lf 2483101701) (lf 2483101701)) (node (lf 1414163272303001626) (lf 972885277557702724) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 958515) (lf 14362001432)) (node (node (lf 1433759) (lf 792710503452540940) (lf 1433759) (lf 1433759)) (lf 44535120453641) (lf 3227925) (lf 8486484144393913319452)) (node (node (lf 711654513434574986) (lf 107756837699604) (lf 711654513434574986) (lf 711654513434574986)) (lf 14295916691) (lf 3391829) (lf 14362001462)) (node (node (lf 3288653861) (lf 7969786163542802956324) (lf 3288653861) (lf 3288653861)) (lf 6241869853) (lf 1105974) (lf 119860189937736))) (node (node (node (lf 319495) (lf 720650714149552136) (lf 319495) (lf 319495)) (lf 175926223011888) (lf 2023543) (lf 900805692213264412)) (node (node (lf 10805715085) (lf 7674539165976971395084) (lf 10805715085) (lf 10805715085)) (lf 119310502109321) (lf 3277089) (lf 119852807700524)) (node (node (lf 2214846487) (lf 747680006213517334) (lf 2214846487) (lf 2214846487)) (lf 1761367) (lf 3424613) (lf 105559827677242)) (node (node (lf 11678343306) (lf 936849888703545382) (lf 11678343306) (lf 11678343306)) (lf 6913040483) (lf 15435874315) (lf 15435874380))) (node (node (node (lf 352267) (lf 792708308187611144) (lf 352267) (lf 352267)) (lf 15235326147) (lf 1693419988264583256) (lf 864776894657544220)) (node (node (lf 12013756563) (lf 7969759128750899150860) (lf 12013756563) (lf 12013756563)) (lf 44535388921925) (lf 3391803) (lf 622636)) (node (node (lf 35736342732825) (lf 6272613645666841002010) (lf 35736342732825) (lf 35736342732825)) (lf 1777753) (lf 3375481) (lf 819258)) (node (node (lf 12819243183) (lf 855780697632538666) (lf 12819243183) (lf 12819243183)) (lf 108203214755541699262988326) (lf 117653515894808) (lf 1035944469373681748)))) (node (node (node (node (lf 1597573) (lf 1117019159478976612) (lf 1597573) (lf 1597573)) (node (lf 12416606373) (lf 107764890779716) (lf 12416606373) (lf 12416606373)) (lf 1957999) (lf 105559827677208)) (node (node (lf 647199) (lf 7969930263337716285448) (lf 647199) (lf 647199)) (lf 98530627489893313900199942) (lf 3260681) (lf 85768618475548)) (node (node (lf 48929945346057) (lf 104464342319124) (lf 48929945346057) (lf 48929945346057)) (lf 1712209) (lf 3293511) (lf 475190)) (node (node (lf 12013887651) (lf 87967910117408) (lf 12013887651) (lf 12013887651)) (lf 136354006204616) (lf 3539327) (lf 8486484164185122619456))) (node (node (node (lf 4630618117) (lf 6124994647185017716744) (lf 4630618117) (lf 4630618117)) (node (lf 4094124077) (lf 972885278631592004) (lf 4094124077) (lf 4094124077)) (lf 811059) (lf 119853479051288)) (node (node (lf 1187857) (lf 909804095509004300) (lf 1187857) (lf 1187857)) (lf 48933703852101) (lf 3277079) (lf 10469851164)) (node (node (lf 981871590588432522) (lf 114356189265940) (lf 981871590588432522) (lf 981871590588432522)) (lf 1744981) (lf 3359063) (lf 1035947767908483126)) (node (node (lf 7046832167) (lf 104464611065892) (lf 7046832167) (lf 7046832167)) (lf 1826911) (lf 954873081225707592) (lf 136352864600136))) (node (node (node (lf 1368199) (lf 855774098280972296) (lf 1368199) (lf 1368199)) (lf 106115691323553) (lf 974951) (lf 981870486713892892)) (node (node (lf 11879456905) (lf 6272613637970259607564) (lf 11879456905) (lf 11879456905)) (lf 118760746287240) (lf 3162411) (lf 7114014764)) (node (node (lf 6375596055) (lf 999900282413105174) (lf 6375596055) (lf 6375596055)) (lf 52232641470535) (lf 3408231) (lf 109957874253882)) (node (node (lf 24741897609229) (lf 1071957877524906022) (lf 24741897609229) (lf 24741897609229)) (lf 15504007363) (lf 85764859985944) (lf 7114358860))) (node (node (node (lf 1400971) (lf 101164197412872) (lf 1400971) (lf 1400971)) (lf 55531042054213) (lf 16712122552) (lf 981870486714007580)) (node (node (lf 83418980732527781374738436) (lf 104463000731660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5436465227) (lf 3522875) (lf 14227767340)) (node (node (lf 106113677910173) (lf 7969714100451206758426) (lf 106113677910173) (lf 106113677910173)) (lf 66526426882121) (lf 3473785) (lf 126450683117626)) (node (node (lf 16040452267) (lf 101166881767472) (lf 16040452267) (lf 16040452267)) (lf 1108016365720846502) (lf 7113900056) (lf 14362116182)))) (node (node (node (node (lf 1204363) (lf 5682227753418909384712) (lf 1204363) (lf 1204363)) (node (lf 1507492) (lf 114361960628294) (lf 1507492) (lf 1507492)) (lf 16040911055) (lf 622616)) (node (node (lf 1302673) (lf 972852293282758664) (lf 1302673) (lf 1302673)) (lf 98531217821735768159698950) (lf 3260685) (lf 8043735265026314502172)) (node (node (lf 48930482233353) (lf 87967909806100) (lf 48930482233353) (lf 48930482233353)) (lf 14027448521) (lf 3244363) (lf 13422362678)) (node (node (lf 6778363941) (lf 828753601907441700) (lf 6778363941) (lf 6778363941)) (lf 12765570287955625001034) (lf 117656804573208) (lf 12885770304))) (node (node (node (lf 9463472261) (lf 8191029983444245594120) (lf 9463472261) (lf 9463472261)) (node (lf 4094009373) (lf 118754235842630) (lf 4094009373) (lf 4094009373)) (lf 2023603) (lf 819224)) (node (node (lf 5435957261) (lf 76972793430028) (lf 5435957261) (lf 5435957261)) (lf 48933166948361) (lf 3162395) (lf 3892756524)) (node (node (lf 15944730714125) (lf 693636812966674454) (lf 15944730714125) (lf 15944730714125)) (lf 102762974708232082422267924) (lf 3359067) (lf 868406)) (node (node (lf 7046733833) (lf 828755801064947750) (lf 7046733833) (lf 7046733833)) (lf 122610245099727) (lf 9329000524) (lf 14227767372))) (node (node (node (lf 79174032212100) (lf 828753600028393480) (lf 79174032212100) (lf 79174032212100)) (lf 106115624206496) (lf 7986667575) (lf 1116978477548273692)) (node (node (lf 14027202705) (lf 7969714092754625363980) (lf 14027202705) (lf 14027202705)) (lf 58829979623499) (lf 3457325) (lf 12885426220)) (node (node (lf 14966595743) (lf 936831191234428950) (lf 14966595743) (lf 14966595743)) (lf 135804653084887) (lf 3285391) (lf 116555346772026)) (node (node (lf 1433647) (lf 972881984257458214) (lf 1433647) (lf 1433647)) (lf 13134604255219359170596) (lf 981870486713761816) (lf 119860995244116))) (node (node (node (lf 80999653353768227677749252) (lf 972881982244192264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 97926681079912863791333380) (lf 761917) (lf 85769020981276)) (node (node (lf 47832446984211) (lf 972859988789870612) (lf 47832446984211) (lf 47832446984211)) (lf 5302214727) (lf 3440961) (lf 14362001452)) (node (node (lf 105563922088080) (lf 936833390257684506) (lf 105563922088080) (lf 105563922088080)) (lf 48933972287513) (lf 3375485) (lf 7822320312737077985344)) (node (node (lf 1450033) (lf 972874283515314224) (lf 1450033) (lf 1450033)) (lf 1108016365720846502) (lf 442392) (lf 1117010363385938006))))) (node (node (node (node (node (lf 548875) (lf 1035947767908565082) (lf 548875) (lf 548875)) (node (lf 105564995960976) (lf 12752191592) (lf 105564995960976) (lf 105564995960976)) (lf 8121032805) (lf 475160)) (node (node (lf 702640716170477700) (lf 7969876220142187741192) (lf 702640716170477700) (lf 702640716170477700)) (lf 109964384813188) (lf 3227907) (lf 7822320292945868685340)) (node (node (lf 117657878806662) (lf 104463939616788) (lf 117657878806662) (lf 117657878806662)) (lf 7449862223) (lf 3195205) (lf 119853881704492)) (node (node (lf 11208532131) (lf 8191102054232423186464) (lf 11208532131) (lf 11208532131)) (lf 136903762043093) (lf 3506557) (lf 105559827775552))) (node (node (node (lf 7158066364012550996100) (lf 104462731608072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711688377) (lf 118760007336024) (lf 16711688377) (lf 16711688377)) (lf 1712305) (lf 1035944469373550616)) (node (node (lf 1302663) (lf 738667307118788620) (lf 1302663) (lf 1302663)) (lf 40136939708425) (lf 3326223) (lf 9150548916650155622428)) (node (node (lf 85232590831888008332066826) (lf 118760007204884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14430150867) (lf 3260753) (lf 14227767350)) (node (node (lf 95668720124038) (lf 7969759141945038684196) (lf 95668720124038) (lf 95668720124038)) (lf 120410617757850) (lf 1105964) (lf 116561655005256))) (node (node (node (lf 13221798021) (lf 720650711867850760) (lf 13221798021) (lf 13221798021)) (lf 105565935485086) (lf 991349) (lf 85765531205660)) (node (node (lf 5436088337) (lf 6272586616372495335436) (lf 5436088337) (lf 5436088337)) (lf 57730333745161) (lf 3178785) (lf 109955995090988)) (node (node (lf 10738704524) (lf 720658410730946582) (lf 10738704524) (lf 10738704524)) (lf 118761551708356) (lf 3514795) (lf 900825483422728250)) (node (node (lf 58827831877675) (lf 882806693175001126) (lf 58827831877675) (lf 58827831877675)) (lf 122610177917086) (lf 1106020) (lf 1035947767908483148))) (node (node (node (lf 109960827576452) (lf 7969759126551875895304) (lf 109960827576452) (lf 109960827576452)) (lf 5033746499) (lf 2039929) (lf 10469425180)) (node (node (lf 10403111059) (lf 855775198061051916) (lf 10403111059) (lf 10403111059)) (lf 113263322349706) (lf 3473719) (lf 109958276907052)) (node (node (lf 14966579351) (lf 999881587628425238) (lf 14966579351) (lf 14966579351)) (lf 1108004270019068054) (lf 3391859) (lf 119853479051322)) (node (node (lf 7449468967) (lf 7969930279830390702118) (lf 7449468967) (lf 7449468967)) (lf 61029942616103) (lf 3892674584) (lf 126458065109076)))) (node (node (node (node (lf 1138821) (lf 16643981412) (lf 1138821) (lf 1138821)) (node (lf 3691405331) (lf 999913478834339920) (lf 3691405331) (lf 3691405331)) (lf 61030076604459) (lf 954868679756480536)) (node (node (lf 253969) (lf 999873890375745544) (lf 253969) (lf 253969)) (lf 56629748359235) (lf 3178761) (lf 9150485866255372320796)) (node (node (lf 48929945346069) (lf 738678302235164692) (lf 48929945346069) (lf 48929945346069)) (lf 14966972619) (lf 3211591) (lf 7114358828)) (node (node (lf 11476983971) (lf 999903581619077152) (lf 11476983971) (lf 11476983971)) (lf 136354006221012) (lf 3408255) (lf 117660629778496))) (node (node (node (lf 4630585349) (lf 999873890375335944) (lf 4630585349) (lf 4630585349)) (node (lf 1414163272302936090) (lf 107759119417412) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 974931) (lf 117654455762968)) (node (node (lf 1695903) (lf 104463000043532) (lf 1695903) (lf 1695903)) (lf 57730333745223) (lf 3162391) (lf 9150566931048665137180)) (node (node (lf 8043492070650799079562) (lf 107759119400980) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14698602707) (lf 3473749) (lf 1117010363385823286)) (node (node (lf 2617548809) (lf 792723701350400036) (lf 2617548809) (lf 2617548809)) (lf 6241820749) (lf 126452897726518) (lf 13422592072))) (node (node (node (lf 581639) (lf 6125057697579801018376) (lf 581639) (lf 581639)) (lf 175926223011872) (lf 991351) (lf 85767007600668)) (node (node (lf 11879456909) (lf 7969687071156861091852) (lf 11879456909) (lf 11879456909)) (lf 119311039013001) (lf 3326241) (lf 475180)) (node (node (lf 6375612447) (lf 7969741119849947774998) (lf 6375612447) (lf 6375612447)) (lf 52232775721031) (lf 3457381) (lf 105560230330426)) (node (node (lf 11476942986) (lf 972878685722574886) (lf 11476942986) (lf 11476942986)) (lf 7181475939) (lf 868363) (lf 868428))) (node (node (node (lf 614411) (lf 104465953783816) (lf 614411) (lf 614411)) (lf 1613893) (lf 1693419988130267224) (lf 900805692213379100)) (node (node (lf 945853788618670227) (lf 855780695619272716) (lf 945853788618670227) (lf 945853788618670227)) (lf 44535388921869) (lf 3440955) (lf 7114162220)) (node (node (lf 87045020344130017658339344) (lf 855771900465643546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 48934106603593) (lf 3408249) (lf 15435874362)) (node (node (lf 16040468655) (lf 7969786166841337839658) (lf 16040468655) (lf 16040468655)) (lf 131407143526567) (lf 119852807585816) (lf 1117009263874310228)))) (node (node (node (node (lf 1204359) (lf 136347495776356) (lf 1204359) (lf 1204359)) (node (lf 12349489316) (lf 936856487383924804) (lf 12349489316) (lf 12349489316)) (lf 7449960551) (lf 954873077803057176)) (node (node (lf 81605370723245044590002182) (lf 8191291192222633558024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 98531217785703672605851654) (lf 3326217) (lf 85769021128732)) (node (node (lf 18143619751945) (lf 87965628104724) (lf 18143619751945) (lf 18143619751945)) (lf 12396576851988690042896) (lf 3342663) (lf 6711361590)) (node (node (lf 15235113123) (lf 936836690403262496) (lf 15235113123) (lf 15235113123)) (lf 1794139) (lf 85771235328024) (lf 981890278997311552))) (node (node (node (lf 2483200005) (lf 855766401699463176) (lf 2483200005) (lf 2483200005)) (node (lf 4094124061) (lf 972891874627551302) (lf 4094124061) (lf 4094124061)) (lf 13651122103079349665842) (lf 1035947767908483096)) (node (node (lf 1140957193) (lf 936825693675880460) (lf 1140957193) (lf 1140957193)) (lf 57729796874309) (lf 3326231) (lf 136349911810076)) (node (node (lf 1286173) (lf 118754235842580) (lf 1286173) (lf 1286173)) (lf 48933972254741) (lf 3424599) (lf 1117012562409111606)) (node (node (lf 7046750217) (lf 104464611344420) (lf 7046750217) (lf 7046750217)) (lf 6376087639) (lf 13422878792) (lf 1035937872303915080))) (node (node (node (lf 4899086345) (lf 8191093033839028895752) (lf 4899086345) (lf 4899086345)) (lf 106115288670369) (lf 974935) (lf 85768618213404)) (node (node (lf 14026940553) (lf 855771899526119436) (lf 14026940553) (lf 14026940553)) (lf 118761216090248) (lf 3260715) (lf 136347495383084)) (node (node (lf 10805829787) (lf 972881983183716374) (lf 10805829787) (lf 10805829787)) (lf 52232641470487) (lf 3424615) (lf 622650)) (node (node (lf 26941055082509) (lf 882809991709884454) (lf 26941055082509) (lf 26941055082509)) (lf 15504007331) (lf 900805692213133336) (lf 117661971955796))) (node (node (node (lf 1663115) (lf 882809989696618504) (lf 1663115) (lf 1663115)) (lf 55531042086981) (lf 136905708208312) (lf 10469457948)) (node (node (lf 10182981044251920580612) (lf 720658405899026452) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5436465223) (lf 3350935) (lf 116555346772012)) (node (node (lf 106113677893777) (lf 720660609754202138) (lf 106113677893777) (lf 106113677893777)) (lf 48934106505241) (lf 3539321) (lf 7114358842)) (node (node (lf 12819226791) (lf 104465416650800) (lf 12819226791) (lf 12819226791)) (lf 130857387704486) (lf 136347495268376) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 5903588682303826657288) (lf 1335435) (lf 1335435)) (node (lf 1396146124410372118) (lf 118760007204934) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 16040911023) (lf 126450682920984)) (node (node (lf 1433745) (lf 999873891047030792) (lf 1433745) (lf 1433745)) (lf 1646665) (lf 3326221) (lf 116558702215196)) (node (node (lf 10330573015638421454856) (lf 104464610787348) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 114912791167120) (lf 3342667) (lf 119852807847990)) (node (node (lf 11074289796) (lf 855775199671664676) (lf 11074289796) (lf 11074289796)) (lf 12765570287955625000986) (lf 1105944) (lf 1035933474257403968))) (node (node (node (lf 11074084997) (lf 675614717875765256) (lf 11074084997) (lf 11074084997)) (node (lf 105565935485086) (lf 122052770775110) (lf 105565935485086) (lf 105565935485086)) (lf 1859795) (lf 15435874328)) (node (node (lf 2214731785) (lf 1071933684510261260) (lf 2214731785) (lf 2214731785)) (lf 57729259970569) (lf 3195163) (lf 119852807667756)) (node (node (lf 18143888187405) (lf 6125039690877872898070) (lf 18143888187405) (lf 18143888187405)) (lf 102762974726248130400518164) (lf 3440987) (lf 16643981366)) (node (node (lf 7046832137) (lf 828759099599880230) (lf 7046832137) (lf 7046832137)) (lf 122610245099679) (lf 14228185172) (lf 1035944469373550668))) (node (node (node (lf 900799099506311300) (lf 855775197792616456) (lf 900799099506311300) (lf 900799099506311300)) (lf 106115221553312) (lf 16712130791) (lf 85765799723036)) (node (node (lf 1204243) (lf 855774098549407756) (lf 1204243) (lf 1204243)) (lf 99739700883462732043010058) (lf 3522861) (lf 105559827677228)) (node (node (lf 10671579287) (lf 999881586957139990) (lf 10671579287) (lf 10671579287)) (lf 122610110881943) (lf 3309935) (lf 1117009263874179130)) (node (node (lf 3288719403) (lf 104464745562150) (lf 3288719403) (lf 3288719403)) (lf 13134604253569890156580) (lf 10469212184) (lf 981901273710936148))) (node (node (node (lf 81000833945388945089052676) (lf 999903580008464392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 117111478853827) (lf 208914994659388) (lf 1116978477548388380)) (node (node (lf 47832447049751) (lf 82470351585300) (lf 47832447049751) (lf 47832447049751)) (lf 6375989323) (lf 3473729) (lf 1117010363385823276)) (node (node (lf 105563922071696) (lf 84669375234074) (lf 105563922071696) (lf 105563922071696)) (lf 66526426865689) (lf 3391869) (lf 7896107289032050409536)) (node (node (lf 4362477615) (lf 107764891713604) (lf 4362477615) (lf 4362477615)) (lf 66527500755045) (lf 6711328792) (lf 14630551642))))))
set_option maxRecDepth 524288 in
private def p16327 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c260ac8b08961f0b3c0324b0d82d20f22585c39707812c2612a817c960f0be42504acb80520ae4179805b159601fa582c2c300b6125c294831a9607059c0814b01827605c257fc01114c52b9e0298ae68927124c02d4afd83ca129257dc0b1063d2be60b48a6c95ef098c14a4aed82ca014c5764af582e201fc24c84c894db07ec5364af3895a126a56dc4bd024d29e653c80f28af72adc25684b30af6016a567c2f300fd2b3610a84448017040425a800a953f0094143418b8316067a53cc4af0951163619b80f48b132a7c0b845818b02040a2c3c03f14c5161613182968b0303a410c4437891610da2bfc0d1011115ee07a836f020109b623f8501049d09ae136826b088915e602180888ae7054c250456b81b60c7a253c0c3094d158e17c831a85c701bc171456181c62b3a2afc069159915760a68ada8aaf0b0c53c405b8092016a1efc44907bd02060348080810701a404141c980da0722093c06b024d0a660278298852f013c14b407d80d201f2170c06f05c10a560278294853b013c14e429b809e0a6a080c04b02010b7e03782de80ff01a403f433d88960cf219fc44b067d0cee225833a88d7111c235446f888e11ba19cc44b06710f8622483e087b711241ed43dd88920f722a6c5730aad14de2b9853689cb15cc27244d18ae6134225cc5730971151e2b9854c8a7716042bf44db8b02136a243c56b090d14662b5853a895b15ac25644a18af21282281c5790a311406281850089eb140c27a44df8a06137a269c50309a512ee28184ba8a63151c298455b8ac6156a2acc5630ab1153e2b1854e8913163424444f789ee1582294c4f70a51142e27b850a8a8b15142af44cd8aba1332242c57b0909141e2bd850688ff162423f45838b0e11fa2bfc57f08fd15f62be847e8ad3161423f45658b0611fa21bc569086d12262b28436801712240054487890e002a242c4850015069e02a81a695e3117c54741f180ea07c2172c07705c90236038808c811301c404442e780ee0b9a175c07705d506a602a81a8835701540d541cb80ea072a0e6c0750399073e03a81ce8207014c081410980a60422032c05100c9021e0388086811701c4045410780a6041a082c053020901860288060825f01cc097412d80e604b2099c07302652bbe22f847282ff01040bf4aed83f62af226ec56309b92bae02981590205135e1c4846108e5124e249856b099605c2261c4d70985147e27b851e897b15e425e4ae980460a2a573c15901652b960c3819e95c7014401f806080bb00f4028805c94ff00fc53f40678082019a570caa5091d090e223824295bf143c28dc57b0a350ba603b82e895ab0bdc18d450d95aa143256ec05503d602ca253c2b9062d025e253809695b70124088810085c7103c1714ad9956e1492250c4a1012d159e2c08567086d2b5e024802f057e016a551c00b012e2a8c2424ad58af22b4e290831a95a3014c0b3835f020914262b585088a2f13dc28b44a38946025a1b4c2f9012e0c6c1b484a0959f00ac02480bf0272016c25580f2959b012405b807d00b62b2e55b849a952701545494ac3888e2b0a564c233049913b62c084ec89af157426b4ac78a5213dc24f408580e2033c04241a783d6069a562c46b08fe15bc2c0857e952707ac5494ac3889e11aa2b8c5730ae114b62c0852c95830ffc52c422d841608b255fc0210022067c10d44ab895615ec2484abd861a02ca55dc16104912ac60658ab09573014c0b2810289ab15e426a4ab78ad6124a02ec0cb00b913ae2c684ea956b036c0be44998af61262559c58b0905296e2238a8d0b1711fc52d858a810b010c0424ab180e200f404244a5894a025a288c56b0a210f2e18783ca955f01dc556c309016512ce2b584b2895f15e42574aab83ee2aa602a81a6954f157426144bf8af612fa552c5790a192a8e2bd84a2848b056c0f68255048904c6039813095430274103416f82de2a7e0798a9d89922a6e2bd84aa95330b34031413580e6039c09a4a97813e092254ac05503ee2a4e0c381a680c701440314a61844e11d2528c04114c113a603981348487113c5284241848602b4120448b891613a20c9c19103261112548c1a104412a3e1c58472891b15b4246858b151b113c24144f989f212342c58a8895170c9c1c38344951311642414a87864e0d12542c4f909c31634270446d888e11b22a0c0fb044513ce2a0854709e514f62c6853c8a6b163429a4203840a080c0594a8381f60d6a0f8c1f103952a0622c822094ff014406a805c94fb29f444a82ab111929f653c8899055e222a53dc0a1015e05e253cc2c10552224202fc05101a6017a53bc513096b157425a4a7582ba0f1a052c0a50156009a539c47f0a9a15cc2c1418b831606342224a7188c20f02537c05101b60b3c02f4a6d862602ca535c439087e0d92534c15d0785299e069815902f129960698a6380a201720bfc0d300a20b3402f417b82fe02740bd43698af214821b1c36908760d8a52fc15d02f10f1603b826914bd0f061e280af0781298602880d70596017a52fc30905c9297623f824d0afe160427d4a5b8b1a15f252cc44708d60f7452bc56f0a9716042a54a5588fe13742b1858494a7110c10c4a5188d6293e2408a4d8ada292e2c6858a949310fc21d83f907e607e40d34a47888e114c23641c183460702234c44708d1) (q (ReplayFast.packedGroup 6 0xd9a1fdc86d10c90fde1fd843907ed05f6053809b02f902ae09f80aa8b3b16744b8813d11b1167609f813911950d761a683c880370e841e3400d80360034143435b84ce0b7a19ec33d104a206c09d8822867b0cf440f813d10810cf609f8139103902ae03f8af301e902a62d0835d0152167c05583890b6e029c04d817d0b5e16ac2d9810b00a220c4155882a815720bc41e859d014e168404d859f02fa0d741b680a9062a01442d680ab0b6e045c1c582d30b7e09bc2e0845d06460d6c19e40ab8156029c02983c9128920f6417805300a2029c05583c9107920be2cf85ad01f617022cec0a7015202ac1e4859c8b67014c028883f055620e22d7c053058a0ab44b08111132916ae028884d0556211a2d0c2270b5e11d422f88730b42282402a85ab13a116be113847508be21cc50489870b9616ae1f48a128b3b01442cd8a3f058a223a2cdc2ad0556227a2ccc46114c10d762d9859906ba25422ccc35d00a216cc44d447786460ce21aec0550b36089c23b8b5706ba16cc22f859d0b3220bc2d7835313c9166e2d580a905860c54028884b12be045416b859a92bf029c04d817d00a616cc4a2484b823a167a2d5c0a9062a014c02885ab10720aa416b85b68b57167c053809b02fa02a418a80510226212c43982d70b5516d61318b1c8b57167c4b3896312bd02a62da8873015202ac0538053079216ac1e349678b3e17041bb85b692c7014c193836692bf16fc1be85b690e702ac0538461079116d605488730b6a20bc4a8c05513d206dc52245af80aa014c2d7895090e70154029887312a202a4577895d8b5a068c2e5459996e61662439c5b506a602a4417805513ca06dc51f482f80a6014444d883d06a6223a2dac05301520d8c2e045b38156029c02983c9078e11842d5c32f06cd0d7605580a700a60d742d981150b5625522d9c0ab014e28442d5cb5707910d7605580a700a22d5c1e488728153167c05485ab0156029c1e4838706ba170c00d800d050a20bc4ae899312c616cc2da495d80a604444ae85b6905f014444c888b110a0a942db435d8156029c1e4835d013629840be45ab814e026c4178b770b3e02a42d5482f815202ac04d831f141d170e055809b063d16ae2d585c3022226622e1c05312ce257c15985b68b57014c028883d0b86212a054c59f071216ac11380a88b87042c41740a9814e02ac1e480a9048e170c028887e8b87261c0298b790b5f06dc4b345ab8b3e029c05583890792261c29a85ab034616b22d5c0a701560f2402985af0b56170a5bcc0a701360444113817d1331261e053809b00aa014c028886312a204444e8898716ef089c0be4b759512165612685010b2921b60d6886c92c7264c15f899692bb2574159896296e7068c2d049e380aa0acc0db89e2933301540288987109606dc4cc4b71836606bc4d44b6f94c62db60098aa896d7125428982ad052a001402d4b6984c60a8c14a44f7807a13da54cc04115312d9e05780a102f92d8e13482e496bf064c55444f78196018226cc1c909b213dc20d401d80a6041400e80b296470f3c1ed4ae982b607ca4b6c213043524e60088ae8920f08e40ce820103b52416022808c91df21744e388c7854e27222e9c41707d517164de89cb081e275229ac45f08e90d6e295853506b516f61d880f116bd16c60ce83e08b5703ec4aa40a3814616aa2d2c47f09ea08b2051c0a30b61165e487813b114d159659185648147165c5ae80a28b4707540e888ee8147028c04c81788b2f241c5ae85970b4a231c2d145a5838e169403b80730b8a0e9c221821a8b4b003c00f819e8b2f165c0e38071001e007c03985bd0b4a067c5b185d28b2f01d4039893900ea01cc4b688c7120a042c2cb4b6591be074c4d54913879e0f7246ac24904b9231e03a88c711aa04ec09e891291ab231c0388075115604e446a4b6380f6067446145c58b8a16922b8c5650ae22c9a5b0c45d0a812d7e191837306752d76038807302892d562ad84f0918f01c403a8073118e25b409f890491af088c5ad846a8b17162c2404197846a065a2e2c1250b89232646b88c8922b114c5ae48d796aa245409e88d6919323244b74b5d844611b45adc48b0aed2d6603b8073065e0e9a5abc46108ed241e00e80a30205233609f813911992326483813f11912d5609c813b115d237609e88dc96a701140444197838e15f4275822a832b06540cb844496a306fc4e94b4f82c204b25a6c0d91697056c0594b4981b22c6e0ae80b28b77295c23545b9879e0f7a2d9c5b90b6609d42dd45b984ee09c42dc443185de0bb4458422596360a5210fc21f086208925a3c02905de01fa5a2c39b05bd2d0e553849d00fd2d0656c83188b1b00e42c641f380ea07cc05944ab857a0cdc255805a967f038407288a2895712ac07a4b3d81da13a259dc047004d2ce618283e5052d29360af80e70209291e06780888907291c5268482966f0f341ee4b35822e21f2599c32f07490a36194834285070a0c00a828c96630ca41a24b2f8a5a152c1ed843306712cb6194834896570c9c1a34b29876a0e92593c44f08d92c9619483a2882701bc0368412964715c42364413879e104a55dc1f315752c860228086963f12642874b1d805e0a9c14b8b1b95c2016a1dec3bd16330cbc1d14b1782be039c0964b1581da04b2589c15f02052c460cf82110431) (ReplayFast.packedGroup 6 0x2eb611a822c97570a9444640a5866604ac0528b9596ee0e9a052c3a3074a0b9c09580a496e304a41d24a438056016a3bfc77f10a62dc44ce40eb81d6111251fca3f0b36290a5b5c2110426009a434c0450afd1dfe434877e96cb0c2c18f4b0393ee22040d989de95072dac3d34a4f889e293a217c42f06712a065b287ea941325b410d8211004d21a60dc81ad10b91f6643a89f50366274a3c4c229043918b631983b70c591dfe4df8b7110d11df627285908dff113c5d545f78bee26fc0db88688df3100c2e546f1841618c60d18a808c5303a41b3461187562822307c333074917de0da81bf10b90dbe30785f706fa0dbc308460f8f121df41bb860e8bef18341b9877e8bdb17dc1b8837f0c6117ae2f5837106fe17b22f5c6f106f217aa2fbc7d906f218a229bc2751729117623183f4873b1be437f83730bed0b7622e832505ba0eac1db8a830a6e0e7216bc36716060d82168c2d705a2298a541c3b7064a2a0a29ec53d0af92eae22b84590e5d2ea6113825a974f08e42dd4ba587561f3a2e1c3d50b852e8e2298a3c9743011c1438b9f804a067a51ec3cf14791236227848c96eb08e45ba4ac7870a2a1a51ec4071479091e12381fb03ee0fda52bcac7062d11be0ce846f14ae244a5cec37f06e218b25cdc22904312e6613783de972f0f3c2084b9594e62c8a5c9c0d3028d2e460d183ea971f12e427e4b8d870e2bba5c5c19d0db52e260fc8b5e96fb2df43d583730c352e1e05083c8949f293c2364b85815e0c7a5c1c31307852e06075810696ff2a6c287453d8a7a0e7a5bec36f06fa18b25bdcb73008a05125bac20116e92de60c383f896ef0c3c1734b6f946a2dba5b9c143028a03340444b6f8f7a0eac3ee4b6596ca19021bdc37b16d70dfc30d4b6586fa1ed2126c20104992d5e18783c886eb0dd45b28b5686eb1f5c3f583750f4d2d961b8837b0f552d5e3da836f0ff115962238564969b2d341bc83810f552d3630d83750c592cde05083c2963b07a40e54a9d81ea2a740b84b1384d20b9a584c17704b9165621d834108e514fe2ca848085d709a417545378a6e14fa57ac10306d52bce13783488ae3111c2b84acf88c61112565c6b707661f4227cc4f9049d2b063e583b30d6129f61948a6d808e0d222ddc20114b915162dd8b228a2b151428a4a4184ee2cba51ec19d14b128d61d483af0f8507ae06a81ea94670f342288ac08a6713f425c8120897714cc25d812087ff11441ff408d80860232517c3f7152610a2508c3710fe9283e507869f07661ef2507c3af07621a4a505c30905cd0ffe1ff846a85a30b4402082d687bb29cc1ee45b982da18f22a3c5470b71282622b83b7156527a622c84808aa314c42a849e58ade11aa4f1c46107120d822d5c45f07e5155e2d5855693330edc3fb448d891a11b24c9c53b0ade2b0a4c3c56f08d1261620b876e89071164241482b817220aa4bfc0c316d525f606980648b47168c5b2481f862a207a439c07110e5208e06c8b08810300cc04041eb83d62dba2d0c2b30b410b1e41182c692eb02f4567497183da2d324b3c15d0791158e05e8aca8603031c2b142e386020b8a2b0c1170ac1157e014855e92c706440d444b385ea12ca00dc1630035212e018884a92bf0564082495181ce2c4a174c2e905ce0ca41348348928b061c5544343870a0d0a497c401033a2cda496c1eb035523760c381a88533098c14c48d981a2022a1e3c31302d20f1a348c3a90d21233e13b85b88d230ec41d786909197176c2eb837b0bc920e641c88dd12e9227e31083ad0bb5207e15688288b5716ac53e45578b5622642ab889c8b57207c2d5487380a2032c5364871859e13da436c189033d219619483a48b870f5c01344b384ca0bb416f41f1831e07c201dc03b056e0f6413e401b861e006a00bc37306f21faa006c0170b860a9c15682b3001a12cc51948478282021a2e1c00d0b86005a41ec3270691170e14f80510b8620f207bc10109622a6c07b484386420daa415c031105521061538a32907304fc09c88ce905f055404dc3590201005e04d801700aa27240db8a0a850b0f145988284802f0a7c04d80170b8620bc129817c905f28841628a1c9053210415c82bf1475005e04d801700aa26140db89948b130cd407a4017905e026c16280171052045c05f802b107203840a685889073014c4b0482f8966026c4f18a3a802f12cc41480a7002e04dc09c882f025a25f2417c829026e026c162882f002e029c096482f827225fa259c29f0b85026e0288053107220a4438809b105e211c0a680e10216040425984cb053e170c44580c702e204dc063805100a620e40a680e10216040425984cb014e005c0b8812d0272210a425c13f017201fa417c17d00a2094c43c482b827e2bd2055c031017202aa04dc051105221c41a6805100a620e414f80a70136259c446839310562ddc423482b8216167a414c051001a20bc4158051105201441528830907b168444482a11131168615585a0905f20f415f882f126102060eb8080908328ac1628a2e907b0034496882f85660a9c497800d853e00322d7c2af0576220a163c5af145a0b1c51745af857a16ba411c2a705660ac451a481f85620ab41598a40903b123456145b391220a8c44445af857e28f22d5c5ab05860b1451e45ab946e0b1c51d45a1854a221221cc43f0872))) (q (q (ReplayFast.packedGroup 6 0x22a40f088ad03220a7c2864191813622dc57088a505ee031c001899b1035061e00f81911151026e549881b01d6229459f88b9053212dc0c388a11166044c04d88ae967f2e444568a9310360b3c4cd42998a2e2cfc45e8a931036007c454829f059e0b2c45c88b311620fa414c834f06a62db445d4b91917a007c0da88a8967f2a4c59f881a96db059c4504b3f813a0192549c8bd003e06dc45448ab915622ea0b2c8a501d6206a04dc14902ca05840b488a1167e026c45d48ab82d222ba0c7c8a1030f0594457401f815a061c5544019831e22ac00f801903ca22fc5498af911760d644594a9383be2e444564a65861e22ea453ca93114d03ae44380eb115d221e45488bd1506221c45640eb83ee2db453240e9820a03a40754b9181ba22dc5c888b301b2229406a881b01ba22dc05a80a1013a000c1ac834d079222ea5c8c2f711652dde4cd88ac9677014406a80b296470c341e44b1384d62cea587c2a11162010414f806283230fa445e4187830e064410d4b05914e06ec456405f8022017a570c15b115d2b3e064831a89b3079426c4a83836a22f2540c8bd146306d40dd88a9114e225654a88ae8a1b143414d4887836229fc45343818702221c1568a3087030a84153889486f72a04541837b0702188a51cc32706d526ee1bf87e4936306fc0dc89ba91ef045408d811d11ed150e2a1870a926726c449982f1116d26c617982ed11690a2e012828a9213098c59c487585ee0aa418d485b808e0a2a429c2ed097521460618b04909f002414a47d98d3626c44e981af10e91a6e34d81b70362214a34dc99d037a21722fbc5f70fb10fee1fd885b1212213c1fd885b12122142344ca390d360df43444a3986ee0dcc3434617866e0a8c30b485b87f606ec0de81b110b5213e0da884e91130ab41508888933703540324897912e0acc51c4969864e2b3a486c44714b90cee1918371067520e641c890c921f089c29a4901887a11041f94829856620a22cbc597120123464688969027a243a484c1b7037e06f44cd48d3827a234a2cec59d12112ab642f81b110a92a7e2888296953b10f410b4433864210cc5cc83488cef0ecc33b4803974a200a539c277164529a61d08a6894c32a9429c49f995c2091a4facaa50a090896061822493df0dfc31f40a9807202a24f5c45b172127961198a5c8c5318a416b47d1846a1f424e1c013153d26be10882169353034c0bc49a3857227e248dc31313dd2166229840310b22d6c56148598346169a1fdc91b07f6216248dc91b036606bc4d7491b934606e44e1491781c2053454e457f808615fa488c20b04550d0e1938342918b04fc09c88c483eb0d4c2ae41cb83ea072a0d6c911136227d40d689d2922324440dd81b1137d24464d481b51339242648488b29207240c454490d9172243409d891a9213245c09d89089207240c09d891092ef04fc09e8976805b00b402d495d805201f24a7c0e50201253618783a116c524d649a82ad126124fe014805a92470c24589491f825a20d6008883491f3058c096484d82ce042241ac023050d00ee179884b0076142e285849e8df3248c48f81b1125517c606b8b0e8bd7031c0b845d18cce068c35945cb928a00fc04f8a628b8f117c23081ab015a04222e0c109020e027400880608b7f0aa418b451584d22dda20dc515083516de0fc81aa8b5b059408444bb85ea0c6219fc4bb067d167e11d824e8a8717c41bf86f4873b17ac1ce43bb8776049c25f85428b2715642c944f3846e14ea1cfc4f3073d11de1b88477164d036e0ab807301b62ab20c9c193035112ae01580e3027202fc09389eb00b511461818b68848f0bf4133829482fb00ac25540a984c60a8c19b827a814f29cc1ed405593920d644e84053821a042c426400d88a2174400685b709ae1704053805300a216b4054817d0b3e03ec02a895d048e256c0db883680ab01540298051106a24fc08b88f8815316b422885d1001a16dc26b85c101520154029859f01f616fc5788a8f12ba171c1a7894c8b7f11442e8800d0b6e135c2e085ad0b3e03ec2df837314c2171e22885d100aa014c22f895d129611c44a745a784160882228cbb10b96114437c89e50a962ec42e585c7125e169a5d8cbb7176111de2b7852d08ed2ec602a8bb107ed0b4e18a82d2976f101c2e3497f832a072a2aec10b0ab921ce0b48872810302ec040457b821e15ea2aec14d1091089615c802f00b5000e088897f055a12d42ae8009000608925d5c4490a752d660cc83e093df07bc5a449ed858e221c5d5889c93d712fc24849ad87460e9c1de81630165269e3d383af0f452696194832d09d123c60f883f5083e072a476c15709d123ae5ac80a5004d23864dd889d035e27aa3e8c1c703b116ee1d785ba8ecb1d941d587568b471fac1d787d083af168c4f688eb03ae269241dc0771075183e20a8a4e83a307444f788f103aa26b20e8c60f03a2075c476460f91c2074c4d3420786160f220f4c12b0c1d07360f481cc816302c41034bb58082018a5c2c09d17092a860568aa0840f02841034975806a25d247ec189039d20ee1348026905b20ec48d882d022223f24a1c1a30fcd212607081009077212441d811712852126085810d10912ece4f08887036627e25d8c4150485093611c824c975f03cc54d8522966f027459b4b5796ae0e9a210c1fb0841) (ReplayFast.packedGroup 6 0x29600880a4908f033442341e18742078244ac0b9160122160a8894e8703074c4ae42c3854a242207fc0ff07020ac415482a3110903fe07f82c3057a0ad444542c394560b0c44140ff81fe28b20fbc1f7035522362728220910f03c419f485785020d1a40dc43504411b5e1058b608a7b0eb4092853c8d6f0ebc520436188c60c9c1b04675888e264a07fc0ff146d19b61948a7d0315174e1e985d2877f0efc5b841db847a01ec1d98a5503b517ae5be87a70c460ddc3eb45b79302252c088885c8a8b2a1411045418416159a28fc54d13d5146617b83188a1700d413d850b00fd1366101825c89ab0d7c526400385ee000a262c1190bd5130e08c858c8957045c25544bb8976192c1198648897708e411a866c893b08f411d86dc891b08f411b86d688fb04b409981630745024e1c185390a322a942658295012a024c0b8447794c20e0a0bec0e302f911ae17f8b448823010c0a2422b88222d54115440d959a11d21edc035017204ec5a1812687a30084008819e879700fc03143b9846e15921abc9a1036e215a1a8c27707b50cee0b6824f0a020ecc23f4231847608cc33a4017802e08c41bf87d6853327bc3f3427980ee0c3c58d4231802e1fe20f3c157135106160c2864083c3058c1e54185973a188a07fc38105722232079c0f303c2118c07f87610416113421d834506da2c9c527856d082a138454883f681ff03fc21d80f306921dc407f844d04de1db4203854481ff03cc0f0846308760f0c07f818481eb12b407a41858c5a12341b6834481ff03cc07f8185091903fe07980ff030b0db459840ff81e60ed4432812308760ee40f0820b088e11341f18b27122a293c2b7835709da159c1f88231030a103426c40f381fe0784079876d078618f20e4c41507ed03fe23187f501e71134079856f080e11aa07ec22306a22a22079c1e1026e111c231844d09da14b414c849d0976082c262837106460f0c5938915091a293c2b3856d01fe03f41db83cf07a2138411081e7098611f419d847704f203cc25484d5097a072409382308987244411681c90986049a262c46305321bf225dc2990d9d12763eb875b0c460f0e10580fb06f2245214cc29907861ef2218c75b07df071c105823504550f0e14c84ed03c210ec1e1837107de2eac3ab8a3507e32eb40918b2909190fbe11a875687870a6423187c08533101c23182990fae0ebc13b8b9d165d0a66561856d0a5a078422681ef0c46067452c843509c211342a041e188c61cb40b28ac30ade152c296873903c21c9c39081ef86e205220f0c43d08760d2410d826f16b1063e1a282c906910596203873882930c8c13b83af067103ae0088b7281d31adc1d887ea813707ec5a54097818a0522002c2f9017a0bbc1cd8127098a2a9c28f849d05be001403f4051818e2c1a00fc30b12cd006654088ad117a006440d81b7037a229c454401981360f8c00c801f031e22b200fc019012e22fc0518051003e03a445b830d126602ca074c01901360f8c4598097117e22f40518051003e0bdc1558a8303f202cc1888ae1116a14941338a9e8033026c04b88bf02ca22a41f883ef117a035445680d7116e22cc15582f707c6007c00c88a1159e1494288829b069a03a200cc165115222f406a88ad01ae22dc45982ab05ee02d404d83e3009e03ac452805103c2053456785250a42144414b85850536001c13388b1115e128445a8041003220ea0b2c8bd0142027c05188aa813722f405181651152026c04f80a11155026e45988bd02ca22a41f48097117e028c028801f1506026c456418f9166025c45f88bd0146014400f809b831e07bc45b88b501360bdc1558267052e14442928317086206460208a6282cb025c2db88be812f22f404b83e51165025e4438097117a24b446e8b04812f10541fb8895082a025c1fb414983c6129204bc8bd012e22dc0a480d70146007c582831d15b9052604b8165116d025e45e8a31115a266c04b88b9116622f451888ad0556026c07588a5059a22c42c284bb0a2222ec29282990321025e45185cd116622f4155809b060a013c05180eb10ea14942948511052e0a6c133834d069e22d445d83c3061e052404b48a3916622f451888ad01aa0aac04d8305082a028c00f83f715ba228c58788b1059a22e443a85250a220a5c14d8267069e299445a4b0f916610541fb88a3117a028c00f8a31115a035456e82ab013603ac45285850976144445d8525061e0642451c8bd14622dda0f7c31103de2cea1e1c8a5003e053c0a588bb0786228a2c2c2f705421612570c2f7161e2b3a55ec2c9063d2a4e1598b38831f03740c74a83950622a2534c30f14d10f0e18783a1078524ce0fd88ae83c324cc54981e111592a4e549881b037e22f2549c933013e2bfa499c01f049222ba455c01f036a06dc4568b3b1035143617c885086d3053c1b444bb916612ec1f288bc897722cc13182f7053e0a5c169c5110a4a0c0214cc077003e0c3c1698b3b03c307b44574191862a22d449984ba831f07bc55e4187817e047402d416581ae01920a4c01f03ba078c59d88ac8137030c0638164803f22cc00f818e809b0a8457b401f803e0d64455401f813622dc57088a5018e0bdc00f88a9009a052404e8003103622bc0b088a300d6061c0c884a50a220a6c14f80648323061c04d88b715c2229417b80c7003e)) (q (ReplayFast.packedGroup 6 0x6540ec8453088e127434582410a7627cc10584e3036a08820cac0ef01fa07f424e868b039a090448689f10d0a071c32540fd83b6097c077849d032a09041bc89f1042e082c22784470a7615f452d85710b4a138c2c784eb076a0db407e83610dc5097e077824101de07344f88217093a07f40ed825f088e15f42b4890d0b4a13ac26e87cd17161b6c3e8879684bf111c52e8212842f097c3fa41db83b603bc24e83b8832b23f40ca8216877309041bc81650416113c223856506da1174363437991e2084c10089f284bf1d0c0e387f08427101c3a641db81de2a8410c82110426069c08183f50872183a077c0ef03b603bc0ec825f0d16114c2b2836d088e15f410584eb14b61174352425f81de07640ed84530aca177c1bf869e83b71a2c11a84070cad0766203866881df245c07741c9880e1c22077c1db03b203cc48f816508a6111c29d85650b1e20a41e8821503920974575836d1662111c051813301de25a438e86e506f2169430341c9952a072424041db83b209641dc825e83b3247c0b2882903fa0664223857d0ad213740ec88f109d6169438041d9888e076c0ec8757038e101c3ea491f9106245e11e823711e3101c368488b8422086a441c16508a620a41e8856506da1b1c23182d7087e215e5bc833a88730db4363846308720fe2414c44104351fd6203871689e713cc3f246df880e1b7a3f8c4070d850b6646c82d88e87101c3a145a19052168444182b711151c7e1d983ad0e3d1f3636f87a1038e1d323e3c6ab07561a52205c3ad0f8903ce233840b01e51ede0218146801b00341d147b58f9a0ebc3f347b3875a0ecc3e3463f8c7e1e6a3d8c62d144918fe359816d0c7d0dc61b887f485b3241402e82d88f5b009400a819e8807101c20147ab875e1f92201c403101505d60ba812902850efe19783be8f4f101c20587b68f472cb448f88648eab02745c3475182ee050a38ec4070fe91b9620387fe81df10fc42b80ee8dc7101c3f846c78d8e101c3f246c7880e284225dc01112720b5224ec49d09751a3611c86ce8d17101c33c4687880e1db220ec41d07ed19360b480b286e30de41b886248c0b0ec41d486aa89e70ec435844338216245a1ffc0f30f690ee60ad8a9702f103ce07984470e3a0ee41ff8753046e10cc27587a30af910ce21987ac87ff03cc34543b98e3a03cc1dc86870c0a1ebc346820b08a6111c27984e30ade163c11083ff090206840e487b0886708dc22385a487731c7407984330c9a0ee4346c8f10f4d0ee622983b88c9b03cc38e8433164e15bc3aa875107621b1c11e8baa88672c9c2b7866f09da1af43268911038e1a321b2c3b5151903ce079836506da1c743a98a870dc90d9638e87530f5e082c593856d09c2113c11081a1149e10542b7854b088e1ecc1e784170a821ec4219819907ea086a079c37b0e3a1d4c3d78395149e082c48a80f909060ed4593856f0dc6114c22387b3079e105c2a087b1064203cc1b246e58c360f0c3d546e38a5a269c4ae86e50dc5257611a8baa91971eb41db87aa89d7292c2758a89076a08b409188648b4b04941d685a48d0f1a1c1bf88ca8c0b1d441bf860488bb116429d8ab309c6163c1da8221044612040d080f9082a11723dbc4030f6d253e20a81c7172d1e8e34583b30f4525060ac810891a3051c0228a468b2f2cc41a2832d0aa723440a245478a8e13ba2a8c5510e8e08e436343fd887e0ff2269c4431735009e0ce892f0402154c2698596801b003401340ef801a03ba13cc00d04f1136600684d8927f0034557493b801a2c4a04dc00d0135036e00680da9237003448d48eb801a23aa450c00d114120ee006883a926700345b5491d801a282248cc00d15d124260068b4883e700340f94901801a25c2374c00d15f1080e006820281670034059433b801a292211dc23b06751b9637486e103de1b92478c3b10d1509b60b6826c91b71adc4c34551846a08cc36c435186a215440a448d191da051a419c8330435230e10d8443068922fe1c588bd844e11e245dc2f7052922e61cb81269067110c1a448259066043c41248b7811e016a053c3cd014d21060a78170903f294c1a447bb846a08dc32e47b98f72205420487ba8f73101420087b8814b029444c884114751106220843d08860fe45c489008fdf011c58846bd846a08dc32640a5903e0294448465f8d7a08f432f45978802070226fc4df0b2d04ee3f7813d027624623f7c0190272236a352c6a9076e1a9226fc8d1027e04e44614333833a137c3e8433185e600d415082630b0a27d413e41858892112c3f74017802e0612013c3330662009a077c43f01dd0bee17d831a916b0a4c2ce48b3916605440a6896e916724ec0a589409163111c56247bf86220b9a22eca6b08b915ce03585728f4b1e943df82750fa51b2e11e86ca915f2d343da48ad86b62b7c12343f5887a11041fa45458a8a093a2e1c16302610456413811511f50e7e1cf822c81df03bc2e148ab923a014c4a342d594c60b52454c35f162e2cca0cac441087a110c0ca88f0874f11f41d340ed81da04ca44ac14b1129174e22a85d28957052c255488982d22c8a43ac0c710e9029615588888043008405248a783662d421adc2fd06b5013617b804c914b056455a48a3816e24fa228c34f08a104d60af813481a30344590457b81c215ea450c32f1359) (ReplayFast.packedGroup 6 0x89c125803312a22b444548a3f05d6001449a81b3022e08442f085d50bc611bc2f24005906222644108845067a224c071800480670c9c19a834d1472145423e88b3051200cc440801901ee24d2019c949128e20fc47f893d118200cc05f897702dd0a26088888081ff03fc052822707fd03fe213808c815b0b1c5d0822701fe02b4163416f81c605ba056c08d01ba073c595808504ae089c507837b16ca02b41b1895105110b1e0e781d9043503fe07f83fe851b089c05683fe851320e4337868f0d7a15c2109c6950d2e193c34c8ba30cc10846109833c8367265c1568994822322ac08b811111fd02b64f682c70b5e16ca046c211044e0a240468a7b0ad602b41bd8395036502361138289042202341e8828306f60e5412e8a95157220b45a785a0851308445d0883d039d06ce141894504a60ffc2ec81b310f903de07080f68047008c14442118436084430783fa839f0a340e7806509ee05dc0a3428d851a0cac1c9822717420872195c28d0656230c323834486570a0c146c28d0726089c40f838c851b22f41a583750bb5073e0e783e7044e0a341c985be851b0f9c1138393051a0ddc02381cf068a0cac143437787ce089c1c983771116183c3028423084e0fdc17d84de8c1f19140d3405380a620fa146c3e7051a089c0e78393068e17cc314428d87ce089c1bb83e7044e0e4c1f381cf044e0a344f683c10726232c30789b9037a226a323c32b008e0a1a26fc9fd13622272109c4df035e084a07ec07704d203f20e8c1d110b90f9e10e8ba1039e18241c983e68c13182423a437786ee22ba314c8bd05f60a34307837713d9183e45788cb078229121bbcb4d06ed0f9e529834687230e441f383e914190e464e483e513a90816032809f013a081406988d483a3272415689cc839f183c31484f71116177c03282270436027410280d307220dd458a81cf107207442ea865d0c8e194c324802108a611a45ad86d68c53183c44586290c8a192c1fd4645815a2aa2314c60f1116069c31483750722073c32283fe8c97183c314839107fe109c2ab464591c210240108779102e1c4432281c700b2219a314c227153a11d20d3c1a715560972307c3cb071a22f41ba85d70bb5182621e82188baf011c2eb46058aae0ffa0d9c1b3134627ea2edc9ed07fd176643089e10572279a0eac99d11ca07544de45d7973e0a222d0c8391766175c2ed82710bb102b604f80ad02f100660158029003105ce05f8172814b168405245b3858e16ca2f9c43f0876215a1dbc7fd076e20221bbc64106ee1fe22efc3cb043916fe1e58bb50b73086c22183468a6f112429b45ad81f6252a2c7c3ab07661aa22bfc57f07660eac32a457f8c9e0eb4375457b8eb20ecc33c45778d020eb43c5453d8c0a1f7c1d686a08a770eb41d586928a031fa41d787ce89a713dc42e446d876211b20e4c1c9097708cc346449d875e1bb2236c3a90d0507260e486dc88bb0ca45ca8864888f0e5416b444580ca13dc5c944398346174a219c21d0fde207a205c467045200841208a0683b310f40ec4403818e10ca1fac6b10b721e6217dc7a70f71032606482fa870302dc1c043f1818e0fc2001c0bf000506965ae81a4830b111c0c243bb82a60eea1f9c02b0af505f608d817c80a3053c028400582a600121f8c2f70b7d0f861f082370d950f8633982350ca10f561ea823d046a19f21ebc2370c8d0f5636a82370cb50efe5108881054e286a1dcc0af0f450e162318327070a0b5a1d1cb5d06f320cc0b2821a86cf04344b2436583322bcc1f0436186c20ec41d4866486c31c941d686628677071c3ad431d8d6a0ecc3e742d5804219d2168c2d10cf208f436842d1846a08dc32b428b8be608d4304425b821216b40ac825a85030c941db853c84ff0e141b0425f8f8e0ecc20542498e460ecc3344217846e1692109c903118a234c4b54203933220020e6c7ab0f9503ce0798659046e1b4a079c23d046a19ea077c9bb0c79008620180ef0042119c05180f306da07341a281db09a507361a58b530b2d072611a874a834b207c10c8165850209fc49940f3889e03cc01081a5039215940b287648393072411a8686834b028c5988b2d0592183c140827f145e24720b2c16508a611b42b784ed0ada13ac4888803038e0722010c1a506da073407786c708c611045b7832f06ce11141ea83d7004223ac10d8aeb0f6d07be39083af0e4d07a61df832f03d22bd20d2c1a5164e15bc2bb84ed0a0207bc12681c883df084c0e4871b07de1e720d2c0ef01e6119c05181db03de0e3c0d2831d05a1069607781cd03de028c0ed8b6f02ea080c05983c9083e10a41fb81a508820cec1d18a0b0436005457241ef839a2dbc2278463065e110422283d5042e11b4505856d1632292c1b241d9888618a20e6c1d9039a220a0ecc0ef01e6028c0ed81d903de085e414860f145d07661b681d90d8d07be0e482491106085c229846d0ade14b411a87570ec21d6c0f7876c849303bc441821708a611b42b784ed0a96118c220842307e610fc10d8abf033215fc2a9824907e20722124c7570eb61db44678770842f1fc411a87f483b7027c04e80a102ee092426c41d988c612ec16b833b00260a2c16a41cd839a084c11a86de839b08e411988f0832b199c1d9872081df03bc2038ac081fb24cc10c40ef81de119c11480fd01de)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc49d805302f629c42ab824101a2046c08a862d05f610245144023801a0f2c002802316620d1c1968133039e014e1208256804700341e580050bd6073c0bd8241131a21f449381170c35003600280b1004620cc4b689c3058e014c0a38395008a1d54006405396ce259c0884023804600140298065176a027c04e80d7047e0812029c0b10046001411480ed08e2029409d8341032620d45c28107025a090407f83c1043a09040bd8052827700141118022814b03b40588023014a0d0400280a5120a20d409d8251074d04ee0bd8133078204ec352819881db00140bd80b10b722cc4076811b906a06ca076c0b10b72046c5988005106a270c07681070352090408a821d8c5a092208dc55700450456120811481db2cdc5b240b1800a08a41c6826e804700141398bb50046086c1418b7b12c60fec55080b10792044459e402384e603b40118107071a00141208bb502f617ac10e8a1f12ae18641ac824281db00141208273176a08a42ca80ed08e2064c1fd8aa101620f2412487a31195045608a811b021e20da076cb31000a086c076825782f60f0412b427384e620cc1c64273800a08a4137c21b087a11ca011c011004509261408a2880a701645568052848717a42fc8b750c1908b604f8afa8447090414441cf8482073a10ec82d06de23dc344816d104904ee19e813b055a1672109c9c90606274209dc13b12e604ec466890a8333087451f40a788920ebc0534195893a1bd2079c7a504ee03ca0c2c58f030903fe19480fe830b14ec3e14165875e1e32046c407002e119c1208229140d005e2038125011a0db400b8b310725005e0468033033228cc00b408d800a049404681a50746113c234856f0a9608541b28329042102360198199089e11a42b7854b0a5a244c3f4808d0f9d005e1b6846700660f4400b854305322b0c231856f05ae0cbc5b7895d070a1d6a092c407024606642278a59079e0c741ea8674824700cc20540f384e61ea2074c0c706d103960a583da811b0ebc13b842f11b500ce010800501d2028c04680f3006603cc2278a3d0a022b0c2b780f3089e28f44ae875c80672b0c2b7854b0b6213b413b8033026e048c09281ef075218743ab824309060f0c5d6837b060e0392092cac30ade25743ab412386fe1872079c6f508ce150c22788db0dd9023638481cd011a19d2074c0a306f1023611a876c8067119c019400d90760032019c0330042102c2278005158615b427080e902460ddc079808d0486082c231881d06f6088420a83b501f206841fe836a81e72b0c2b7854b01e60f8409286c90d6e0dfc2f34125847a16c413b867081e72b0c2b7854b000a0c9c079892f0d9d048e074844f116204940ca844f11622b0c2b784ed0a9608b440e812307320ed459986910afe28f42d8826f06861f8a074cac30ada113c16888b104be15ec27984eb049102361bb885901e500ce0b28213043602340c280e90b0614c41758443011a061407485830a6211fc27a848b0dfe00cc1118363045a2acc0918b2885d719fc3af87630b7a182a109c165011a084c224880e84272b2c2be8773006613ac39f416582ca113c1758213073a28f42f642138426283c2b24213880e0f8446d821285d70b4427983710ae1059610d8789000a0594419428186ae06f40d88862844718ac3ed86d70e51049633b875680670d9c01986b90d5e1a9c34c84490c2100ce37f8033089215f427081250e5e0a0439b4125841616941758222806700cc3a28809076e10ac092839e875b19b410d421184360f44021c12b0aa6010c108412b88222dca075c12b01d50e4e1c98553072a02742748750872b02245a983948757010c5234395808620ca1c9c3d112d90e161bf860686f7114c10588d686ef197c11a83d686eb068c3b4436786ce1abc1d5869886cf0ecc1d687c88427084c11e82370d9107e60ce81f886c71cbc33585bd0c050cd60d488dd135d029e13b80a68657037418f41e988c607a2163c553058e2dea193c96d07090bee2f08643116a18ba175c7f301f618ea174c3cd07d50aae15583b1075a1bca163c04504210aae32883a90ca90a9e1d7875a81cb03941dd428d9256256c085899082230ba459240538222014c41841b38366041c41642579196095a144c3bf051221dc1598a1485130afc152887884af24a44c7897b0ac221fa0e7c28904ae073a144ca1510ee0ac450c4257857a0a8c43c41b3848206ca128c2eb0a2a0ee417442118aa6022404e84e8840b08441028a15056e2872108ca210422288a125c459090222342c8421d912e0b142cd888e843311b42bb42178892112c31242118542286a102c2ab054a285a0fcc44907b9073e43e82a7143d06ce1e087b0834f227c1d883a90bb905be3bb82350e1d03fe5ab83a4800b08140028219000a05bc21e844307a2069c07f81ce834f0014219416f800a087207fc475088d02363dd848d0cfd00ce35c88090ef2085c3a24005811a095c00288d1006502b649b8367113902360028033050620d40e7808d01462e845bd821b12a210f40568b0904ba23b451c8515114210a40fc83fa815b094c0a381db16a502360e78b8516f621a449184e9028e0ef42b54033851a089c0e7883d0729001607f8ba1015a03fc14189c3011a089c1ff821b039e109c12b81a7106a110417d8905043610f41b6825104ae) (ReplayFast.packedGroup 6 0x271c023802901fa272a014c0a9026e2394001800f138e064442e802905de0bd401f40a9800e2604001817902b6271201fc0bd0151003e001800f053e0ae4032885c801f003c0038981006b09144e2400f83722394066800f002200fc4ce89d307b206b401a89c881ab04dc09e81e712f100d61798035000e2604131833104fa0e44282891b154a27440268359069a034e4af894a800f001c4a5810b124103360018a6281430bcc285400793a6028408b885d000e03342f889cc800f001c4e740cd949a0d3454c84d51392271c4e882a505a60132050c11710ba000c49081190142273a05ac00301432bfc54c89c712f2248409c8ad1016a0a7c16789cd0426031c05080cb80ba239205ac00300c902a652b807e81430bcc52b897480d32a9402689c880a32a6442e810d1241009654c89ce800f0464490400381ba273400182f71391000e00388e50006273c012885d019a260408e80dd139a2144012885d00562482003c0990142001c04f8051130224244df802503290146012885d0052000c4e78007037e03744e68187023a124424a8499099a22544bc80a9138e014417780688153009442e8003139e00a40df81870922126406e89cd05e60142012c9c90196239400189cf000e03744e68025138e02a41778515139502a606e89cd01a6260406588e50006273c1f88523093201464258920804b034c4c080cb11ca03744e682f307e2149428480a91241000e00389c9000623940128051138e037406a8429138a0f1c06e89cd05e606fc1cb80b512f20e844e588ad069a1d5205ac0dd139a0bcc069898101ca038c49040519532009604c80a1000e027c4e48003004a260448481b8804b239442e80dd139a0bdc0df80b502d601440b284cb0a4a00944e38317112a0bbc040c97900d325344e5402585ee0bcc18c400381ba273400389c90196217406689810006028458689c480070d341af80031295001e4e889c9000e2394012898101b226fc0698194804b01a402780dd139a06fc074802501ba273417c81bf0206217406a89bf03be26f40e785250a46144428d84990102272c13382ef048e11ac16f8359019f25e41cb81351295020606e89cd019e02044ce81890395033e17980ce8207009406e89cd05f206fc05a80510a4a0c5c17782f31396033e4e382690f7d00964ea8025137e035442e80d9130206fc06e89cd06021494028c1bf156e045c451402580d2013c06e89cd05f206fc05a809d03c6032429084a10ae605544bc894b01ce040a003c9c913a2001c4e889cb00de03344c080cf137e013c06e89cd037e00944de81df01d1009606780cb11fa1dfa003c0dd139a0be40df80b5063603344c080cb10ba013c06e89cd05f206fc05a85250a4214440128051000215cc00385b712f20a541a68a4c804b033c4df80a103c6077c4ea89bd05ce00940e54001809214942908ab700a2000402d41cf837e03744e680b50635073616089d2837f0a7c06e89cd03a227241508bb5138d06f64bc84d5129506e60ca89be836f0ac44e441b5803625e20d9c85d139206a615989d2833f0e8409a4195914e21720bac35f1295037606b885d01ba229c4df41659302217408bc117124103ae0ca80eb033a0732075c19501d605941008501033e1f4426e84ff159103ae0758017039903ae2d1819f044e14d43da8599141e2dbc0ca80eb02ea041423d81cd079a24bc0f783350a92082c22d81a3091206a41d783230f8106a631185ad0fad05960b28784833f0a9c3ab4199861619320c9c29f12c225042e089951262045c448418d80da2bf20bbc4d902ee02ca0c5c005048104ee002840a82371164110877d1511045622f8113801a11d200cc01900b50446002822882132c0c08481bf036e2702084c86b036a217a01dc04f00de0bf4252402382260424114816b04ba29fc10d803b02220764011403b94fe086c06a8a63008207ac22086f9022a00ec4d981b113ad00ee0898109045207ac53f85f10436110437c811506da082402e803b136a06c44ec411580ba05ac4ef88f5028e04fc2e8403b84c604541f4899f11ce00ec4ed4115821605ac08a801707b2237c09f81470d7504563a089151029044e02e88f30172044c2f88a99140627fc17989251096127c29480b11401044e5028119124904260848113007e172c22f83f9087e062a089c8290213042402e816b028d04260b58ba902d60424089828d022a18fa089c02307120194031809d0022040a084caef0222044c4a8805d11921acc084811588020fd2089c113166a249a089c119023a209a088c1110216044c493411191f604644ab4109944e04644954107931206d44c140ff96620d141a5832d058d03b617a82ed094d02c61508518814b12bc55283590606213c4174023820e0424008809d14c500360028229001a008c414845f014a011c0cf8ae5031a0fe2052c349087e0292029c053136e27dc0dc888080a7014c43581bd1355029622f85f30819008e1c6802280a706ec0df8854804700141148aef001b028c006802300a62e841e88b2d0085014e1c6800d0796237400282410bd621f44ee81b7144d008e0068215000a08a4011847100a6011c135828680a70f2c002838d165a088c0bd8053119609041e0861b12a22564494810b131d008e006821507960014114802305062cc441a89c3020e)) (q (ReplayFast.packedGroup 6 0xb200cc06700f2217405b885d069a006c4e380151242001c4e488ef0032123c55284af15ee0254109884902e9019e00a801b1242019c4bc813d005a17c40a240678036271c49080070082252c0708a6913a22724109882f06b212dc28b8af700c30a944e94029905e0d64012c4b70a2e2bda00dc0151242001c01488e5004a272400d89cd005a02f409f813d130225e40bf885d03a2006424780411296029453489d08083039c4af401b82c2005602088e500c200f40018087002a27444e789c91242006c4bc80e3008223940038137020600a44e34061802a274416d885d00ce024c06089cd084e26fa00ac30f1242006c4bc80e3008223944e78007000601844e3808b0112017409b801510ba16340be82e50952023c1cb8ada80c3010401488e4803702844e883a102c6018400d89cd139e010447280a113a20c3c1d08b63138e248419b8039018a252c2e1814108062602062c0a1033e2742050c01b139a010447289cf000e028406281411302053c0638171099e14a40e68300818b010447282db0036273455880928143010447282db0036273404981371561024e42e80c300cd006e02088e5003604dc46c401b8082239446c804111ca006c4e88309139e05044c082e71242001c1308269138e272419b82a3069e024a020c041130203244e881b50082260406489d1124204fc01689cf01c6052c0858167014212b4261810f138e13241e284bf1171028626580c48083273c03b8921000e010442e80b713920ac445180a112f204f40be80dd005a04344e340a185b60104050815b13a1018609b81308083273c4e48041138e045c4e682a901e901064e489cf02ca01044a582a301ed01064e78921000e000c0ac80610022010408289c71656185a0b2c9cf1242001c14f80f5022e271c4e9833708f20d2c010862a81ef272449083370062001c1a9816516d2025407b4165866e11da07ac9c91242001c4e6802d017a04dc09e897914ce252c0ad80f513a1056e1d0830f14e903d617b80a515a5032616d80a11242273c00380b9029e04fc0168171022e132c4e38511008d028642e80b700cf273c4e5892110ba00ac00380670a1a2732033c92110ba00ac003800306120c7c14f805b091e2a9449189cf138e011e22889c8807f27e402d4009805a039401689210062001c451855f091e12445528a9b007e26fc4908007084a27544e48a9304c200242c4885a807f011c0e9886d137900b64e680bd124200c4003802d139e00fc4e382b5066e25d4050849b001203d201fc02d124200c44e689c905ee273c003800310a2064442e402d93922734490803105ee00b44e382f3054200fa016c02d00060b34033402d939a001c42e81d11146125c29489c9017a2b52014c00316a500961a68077000e000c012829f059a0b244e4885d139a274c45182f7091e2a9414d8391062200b40148980804b00944e6830901d215ac4c04025804a049c42e4025804a00b40648980805b248409f802c8193009403b800301920c4401440c993aa27140038921006202f402d84970a52091406489be824f000c0334025862a2724154802503a10376490813d01c6123c24884bd093203740934145924225e409e885d000e271c2b189cd139223bc13188a313a6123c5528a930846275206ec921027a000c0a989d1138a0c3c48c890101b904764a5811d095a046449080e1027e001c52889c70b1a273c16780558006015208ec1191242000c24d884b05e2271c165805596ca015208cc92101c204fc018800714f21572074c309000603a408e885c81d305144e4815b091e2a940018161138e274c16189d5023203a449f41618612000c55e415b817e248401589c9000e06a402d41459242001c4bc80e30272052c0a2885d005602fc0ad84cb09922adc25f805b024e0434477415b828a217405f892112f2052c09c800702e105161848003023b0b3c18f410f924204e40718007139e043c2c6885d022e271a062c003127e03144df81ed138903160a58007018a05c208cc1fb1389045e134804105960a12087c921029613144e680bf02fa271c1e289c9072e0ac4255410b82962484071894b0216217405f83f302fa13044e38127021b0e5c1e2410b92962484071800714a2271c2c684a9095e07d44e4410388a22dfc2c64101869a0d64526894a81db089456c80ec81fb0aec4e9402f805e061a074c16113890396528885c805b02dc00388a3005a12544e884cd108103764de8381137d03664e48007017e16d41c8888913890216185835c81032a94257829500120402016c0c7000e228c2488495093213345a3889501010006180814f018e001c292852700022adc26688a3005a05cc47281ff133a02144df40978006025c4ea80cd8dd22712054c85d000e000c55b88a311ca15e43ec409b95ae274a007c1a9001d014615089c8806b0ac41a9800f93f2228a003c00f000e260401a85f68053026c4e2400f801e27342f88921000e26044e7810f1296299c0148951028900a600389811242017442e810d1296003c4e688a5005209544e2402980ba17da007c00713022484007885d021a252c4e288230bed003e02e80291296003c4e7810f1241003e014894b001e01444e340298052001c4c08823138900a6001800f138e064442e8029058a274a014c003001e271c0c8877f001e) (ReplayFast.packedGroup 6 0x44e58007001e00d44e7400f8002272c00382c900aa003a00cc01510d2273200ac0011396000c17782ed11ca2d4c4e34009800e000c004814f0032273402080c711ca006c4e38b21026e05c426580150032010447289c9003a13dc0e8401d8002272c1338ab70a2200644e680c71242001c45d802f1486217200dc0150032010447289cd0002272c00380ed09a500564e4829f003201044728009139a031c0a780011396001c0018267003a271c00d89cf069e22ec28984cd0029007600089cb04ce002400c89cd018e0bfc00382ed01da0c5c42e8525005e144445d401b853e006402088e500122734063814f000e000c16680a90996005600a8170803300240a78001139624840038019138e00e400d8025003a0a7c167885d139202fc02d8ab70075007600c89c70012053c00089cb1242001c00e803f11c9007601280191392007443888ee803b006c4908019138e00e4004814f0002272c003801d0076144455b805b048e00bc42e403f85e220aa012c9cf004a14e449080090032271c19b8007007e03f41c1403f869e2722012c019138e002455280468037006c012885d139200be004834f02020d6403389ce804b00644e388c70032271c00489c9000e248401c809100b6123c00089cb05fe16d4052894b004a26fc212839113a5006e04889210032271c01c80011396001c00d885d139223bc01f401b8036252c00483b50002248401780df01c625e40af813516320412017c01b129600944df8019138e002400089cb1242001c21289d5139200bc08189cf10e2239417889d310962c7c161402f924204dc09f8ab111c9009600181df03c627144de89d500ea2bb200dc019138e2484004855d0036217408c88e509ee2484070800113960bfc003829f0052272200dc4b5092a024400c89c7000e026a00cc01914a206ca00cc01901ca00240a78921000e00ac05f84928033248409b813f01a22392004c0011396002417e89c8801300244e24015826e2c82004c019139e274400089cb1242000c0b48015061607cc4de8009138e00e419b82650036217402482bd017e00bc2478491156e140c283827b05e2239403886e913aa0634171814b029a033a00dc9210032273c00489c7066e274400089cb000e000c00d89d510e61ba4472807305e202ac0718978803700244e881690006005418581f3137a079400089cb081e271c4e989c905860f9420d4009802a039400c89cf036e02fc490802b13a205a40018015061607cc00c89cf030e124424c886911ca04fc03e81d50012274a00ac019139e248400389cd002a21740158850802b00644e789cd0006274402088e500e21ba44ea8015139200044e5826713a62ce4288852510e9006600c89c9003601844e3401b8032272454c81a910b900664e8801900062d94003892113a2013442e802b017e016c55b801b139201044728045004a252c0a68050804b274400d804111ca011401289c9000e2484026885d005602fc02d8ab700a2052c526897880a301c400089cb05fa013c03780970111013600d8019024d0106490813f0059006e00c801b003b02e405f84d311c9006e02680011396272417e8019004a271c00d804f00de000c02084a303ba00740388199138900760018025009a0c2c0038921138e00e400089cb13920bf400c801b0922016c42e804f00de010425181dd003a0474472401d82ce0072026c0011396006401289c70036148c4e680c710a501060a5814d0379006e00089cb0006006c5b289cc8037146c00d4025939200044e58041124100664e480011396248414f8025003201061a6835f048e01444a54025853e00044e589c904ce0bf4490800700060b2416689cd10ba274c063802b00b6028c2478aa5052e03341c840198002272c4e482fd138e0064167885d01b2274a00dcb0b096500664e380011396273417680c71392274c00c897902c602c429285230a22146c2c284b307220e5c5c14019939a031c4908007003204e40718039175d006600089cb05da02c2000c00111ca00644c08921027e00940164015853e13da000c041139a00644c0801b138e00544908001009a0d341af89c912960bdc1508af700a329dc2ae404d809a21745588001003207840a1404d8082273402880010032260449081e10ac225e2000c019130201044e680c70036271c00389d1029e01340b881371562217415c8000809b27242638051000e006c4e384cb156e089442e851113a200644c08015009a04040528067816a252a028c01b00a2271a020c0191302009607480148033006c4e38015000e00644728041061215ac4e482cf009e21744e9802503ba108c4ea83f707220b0c18285cd0b6a023c42e8511094a03044df83ab0d35009602083090ad60a7c4e4801b138e01dc4908007000609e406d8ae713a2084c4bc894b06b2038c012882e808327344e480070036271c033885d044a2adc061804900d2006447280871296257c0208159002225e4035808b02a62744187896681170bdc03b8003094a0774059831113aa078c044ca47137d021e17b8069010e001c00d89c700ce2174112848f095e2adc0618049000620bc4e881e104f225e40ee806b02a21292043c92101be038406940698036271c0038069091e0894033885c80d30d3400d8069138d019e0658019802a248400c85f101aa))) (q (q (ReplayFast.packedGroup 6 0xa40008202801f1ffc39880390056003c383801b007a1c1200dc4010035003e0158039001e093427d84db120e01e40758433005a165a01ec53515de00b4075403980822012018c275003d00a612d8954801f013401a804d0052003c22f8a8f0ffe1e44075802b80321c02007c00f007200ac38187930a7a1f7c100844b14b900ae01c802b007a1e5410c80310db500f601c802b007a1afc39a8361006100f601c802b007a0ec415580270fc100f6224804d0052006438284d70df600f43664039801e00ac01c844d007e01243ca87050f660062024c00f0056013401c844d005200fc1c582d90802012438c87830db62e2c0d1807b11c6237447440498056012435f871f00610126224800f004e17bc2bf826c807f1e4c31a88070e661f140b681a3047610b42a24039809a2a3c014402b8d06199432a82010d561124014800f16ea009c52e83b50d5a1a9413f80ea805301240028029022200fa014c02b000a007c01486ab0f2618d43ef816d00b20df40788121171e167a014c029001e00ac310804f034e007c29b8638805300ac002801f00b200a43418219001209d41be80f100720cfa014c01f00560164014866506c21c940b6827506fa221a014c02902da1aa2014c01f0056016400784f9049e0ed427d84fd0a5a12e4014869d04ea0df408f80f901f61a8c075846110860ce2014c02b003e00a401580eb003e00ac02c800f049e13f425c812101e20064379404f800a007c00784090d561e4c31a87df02da0df407880590a66093a015c01f009e1024202802b100d013e0028a8b001a044c538817b1316284c01c86a4809b2014024c185001e0b52023c81b07d9003e1188047046e1d24024876b001e243c1ba87128093011c11b81250ecd011e11886830d56011c09286ae808f003c487866503461ab2022c1a3001d010604687fe807f190400f85df00b20904437403d879a082c22a81a308021bc408d84e309ce15042ac835507d9007e00287af0892154401f8569007a153c00f80090082080437086e714e606ec46740418db21dec3c0819d119d007e00f83fe807f0ffc00f80ea807b1ebc22480050aa2297423f86d90f020ccc3a34035844e1822005c035001500ee01a8aa2807318cc0b68790801f089c487800e806f202c0d18738806308f401840358b520074035806d046a08bc278855b0b9e104c2e44031879a10040fc402f83ee24b412c402d870e0e2c00640178d86005c362402986fa002200ac4590029009604c81da800f08d4003401f95160034219401d804a1c543b680290ee6135c3b08757003a1dbc5778af106da1dc430380090292007c1e780fb04ee14bc295854f09c20f7c0d8821e803b1d5c01284d70ec20f8c1e68401003a00241a883730c0d00a6046876c804b1d4c3b684090c0e0094016800906fa1d5c35b80290ee100b6015801c804b1db40468772803b181c38a876f0eda2a2c3b080fb0802007445f8024803b1d843b787150ea60a4c00e402b971a0452014c5550e2a007c3b7845b03462614174401f811a1dcc1e7800915de0db400f83510ea6135c3b040258eda0e2c38a8aef151e1dbc0d184010482277c2e3895a803f2bbc00482750c0e243c02c84090482286c54c8880803b03ec0c9401b882e10e42c989e88003068c000400f866a0002004c0090de9001e1e98417000d002600d878d0fca002400b87ea80131f9400d878d121e089c00287e708ea1004004800f0e4d006e07587e5003311245d340158472080429f400f88be250c40c80eb001e2e9c3c6400f844e0002004c72703421fa437a800908be1f9c2e9855509da10c2004c7bd03e21bd43f4872709ae1f5c239836d0c460b7407d87dd00120cec4a9400992a221345c083a4800f071c105822a8007041c4c84001800200244c081590b0100064e480091302000c4a5801500020d641a989d1139e297c09b805d11ca17c40164001802a003c490894b01c200044e589c904ce0bf40278009130201bc00d8247000e12c428d849906b60b841cb801913a20e6c4bc801d026e0504472803100fe02ec0418485137e06040e28b1d13790076004898102ae0a7c02f812e8033272400089cb04ce0bf44a5800f00360a741f18019138a0c4c2104019939200044e5826705fa252c007801b053a001c258851b05c2105c4ea40078002272c4e4894b001e006c123829f04ce0bf400a892101c2013c0378007000620bc44289d112f22714571899d006e0064170851d090e060c55d89bc8033000c03986e90002006200dc92101c200044e5826705fa001c001850f0a26146c25a82e1105e22144e88979138a01cc37480199576171200ac94b139200044e58921000e217401580150366006c123401590ba003c4a589c9001226041a6835913a2057400a820703a10056490802b0002272c4e482fd000e00544e680c31682016a00ac009003e2602007c9211296038400089cb13920bf40048981000e00544e6800f138e0bc4472801910ba23bc01489d102ba021401c8af70037144c28b84b5092e22dc42440199242038400089cb05fa00244c08007007a2ac44238a6f026e25e44e7815105460d4c2c680810951003e4a58015139a2724001801911ca003c42e82cb16ca27440aa80091302003c42e817f139e0d4c49080011396001c42484b70a2e091c15789d2801f) (ReplayFast.packedGroup 5 0x277c49688dd00a50006005841700b611241e681a3006a082c000400b805a105c20c845516ea093401381a3040213f426884e50a9a18c410f820d041e012c0aa80410382070c023819b06b2011401f8043003e002a022c0230ff5010612684fd09ca068c10f8027007a008c3fd80fb0c7900b625d802d082e112420086ef0bea08ec053865b0dee003407f402d882e1c3a000c4550442138c2b38321008201641928323005a0004004404180ca0ed408d4033868a10ec030402f808200bc0198045110100be43d802f1445010650b88770082286a008c30d00220fda016c05d001100ae004803100360152003c02b000d004e009802c806f004c01b406980260722033ca8f000d01964f1800680c72bbc003406188e6001a02fc45f000d01761c5800680b7004c3d0405980261e3a02bc0130f090156009878680a3004c3cc404d80261852024c0130c2500ee009879c806b004c3a7402980261b72012c0130e35008e26b80068043004c120400b80760124005400d800e013c1c58005801a001200bc79b002700d40034011800e06ac5af843f0b55001630480068007177c00384f7000a090400683cb088a018c032897d133611840098011013e0274554812d0436110c4bf88c903ae17540118002801f06740264007802e009400e8021000e0fbc22c820b005213bc27884e50ab608840d083f7129e003a027ca8b158e0444219404d8a8e0fba01bc0fb0f3200dc10f84e509fa0934384400180020d1200fc28f003d0126148801e808b0ae400f404380ae007a020c2c5003d00fe02c801e807b101400f40398812007a019c2b7003d00be15f801e8017012c005402d88961c343cf87d3047216ea015c0d70be2161c137400f801e203a014c00f10210096007870a8043003c39f4017801e204a000c3290001003e0128017001e048c3d6802100521172010c08d0042097c33a4029801e048c1e888f9001e005c09183d100522c940994029801e048c3d683d105ce02bc0964025801e02341684017801e03ac046802105a219d2007c40b0066102c09d8467011a008401480eb01de19d4593816f051615d42ac801708ce04ec2058029011a03bc593856d149600942c383d1004204ac0218951005607a41da800e802f0234233802d046a005c42c870c805b1c5c21c877480570e3c056402987a2028c0128ac7034a04ac021821500520e5409489a514da051c232818f15ca094c20e8a2f083e05da014c3ad0421006e138801e801f2a2439c40018002003c3c84001800a00e426b800f0f2200e4113890f005e00a400d872b00021fda014c039121e17ec022863680371cc401783c101f6)) (q (ReplayFast.packedGroup 4 0x142007c02500760f3c00e820b086e1b5a006c72d002a1bf2005c00508ae112c00f80690b15001e0028739002a1c22001c049000a005c00f85fd08b20082000c001000e062c001800f10ee286c01f8039009900060c580030002003c017822d00220cac0c5800300a6251408440018012002c007818b007a00040188a1a800300f4000800f0316000c2ff8723007e006c43b400b8316000c009800d007e002c007801910ed004e0c580030896003c0098877007e180430f800508b20ebc010c01d0466162a009c01b0025004602f8010800f001c015401f800e03aa00cc00701e5005e00382168027001c3d2400f800e0a0a006c0070c4d002e00387ec800300040d189e90496164421a851e80130024003c00d0065001600c8001001e001432180130fda013c01b87f6800b003c00c8449000a001c006806708760d12003c02101d600040038016800b00140c58003009e002401880390016220450d81af0bae26da007c01900c60034010801f001e1124075800788b2105400e806913ca15f40fe84e10852169c00381a10211003e00f8063001a0064004803b003a015c0148277001d007e031800d003203ac406801d0012082c22581970e11006639c80010e76018c00680eb004a00643604001882e1cf41f180010316000c0d1803d0017) (ReplayFast.packedGroup 1 0x240008003000a008c005800c8007000400180070892008c004805908ae0c8c0074007800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16327 : (runProg 6 (evenMask 217) (s16327,get4 s16327 0) p16327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h112 h116 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s16327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5818 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1193 20),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u20 Z2670 20),(R (R Z4808 u76 76) u91 91)⟩,⟨⟨Z270,(R (R Z6854 u31 31) u116 116),Z270,Z270⟩,Z1753,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z4981⟩,⟨⟨Z515,(R Z7054 u74 74),Z515,Z515⟩,(R u7 Z1993 7),Z3619,(R (R (R Z5285 u48 48) u86 86) u112 112)⟩,⟨⟨Z811,(R Z7413 u28 28),Z811,Z811⟩,Z2262,Z3875,(R Z5594 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6729 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z7780 u31 31) u99 99) u116 116),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R (R Z2877 u117 117) u127 127),(R Z4860 u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z6884 u74 74),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1819,Z3382,(R Z5015 u114 114)⟩,⟨⟨(R Z572 u28 28),(R (R Z7097 u28 28) u74 74),(R Z572 u28 28),(R Z572 u28 28)⟩,Z2083,Z3689,(R (R (R (R Z5457 u48 48) u91 91) u102 102) u112 112)⟩,⟨⟨Z917,Z7498,Z917,Z917⟩,Z2336,(R Z4030 u76 76),(R (R Z5639 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z7844 u116 116),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,(R u121 Z2962 121),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z340 7),(R Z6915 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1835,Z3445,(R (R (R (R Z5215 u48 48) u86 86) u91 91) u112 112)⟩,⟨⟨Z680,(R Z7193 u31 31),Z680,Z680⟩,Z2164,Z3739,(R (R Z5494 u91 91) u114 114)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7579 u31 31),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R (R Z2448 u112 112) u127 127),(R (R Z4594 u48 48) u112 112),(R (R (R Z5718 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6814,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1659,(R u121 Z3047 121),(R (R Z4955 u91 91) u102 102)⟩,⟨⟨(R u1 Z389 1),Z6955,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1894,Z3572,(R (R Z5247 u86 86) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R Z7276 u99 99) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2236 u99 99),Z3825,(R (R (R Z5552 u48 48) u93 93) u112 112)⟩,⟨⟨(R u7 Z1135 7),Z7608,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2586 u54 54),(R (R Z4745 u76 76) u114 114),Z5763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5826 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1235,(R (R Z7751 u28 28) u99 99),Z1235,Z1235⟩,(R u20 Z2682 20),(R (R (R Z4820 u76 76) u93 93) u114 114)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6861 u116 116),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R Z1762 u114 114),Z3323,Z4993⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z7061 u74 74) u99 99),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u71 Z2007 71),Z3635,(R (R (R (R Z5292 u48 48) u86 86) u112 112) u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z7435 u31 31),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2276,Z3879,Z5608⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6740 u74 74),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z7794 u31 31) u116 116),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u71 Z328 71),(R Z6888 u74 74),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1823,Z3412,(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z629,(R (R Z7142 u31 31) u74 74),Z629,Z629⟩,(R u121 Z2115 121),Z3696,(R Z5471 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z7512 u28 28),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u62 Z2354 62),(R (R (R Z4227 u48 48) u86 86) u112 112),Z5667⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1605 u91 91) u93 93) u127 127),(R u62 (R u57 Z2970 57) 62),(R (R Z4923 u86 86) u93 93)⟩,⟨⟨(R u7 Z344 7),(R Z6923 u31 31),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1855,Z3470,(R (R (R Z5224 u86 86) u93 93) u102 102)⟩,⟨⟨Z705,(R Z7213 u116 116),Z705,Z705⟩,(R (R (R Z2187 u74 74) u110 110) u122 122),Z3775,(R Z5513 u93 93)⟩,⟨⟨Z1046,(R (R Z7590 u28 28) u99 99),Z1046,Z1046⟩,(R (R Z2452 u112 112) u127 127),(R (R (R Z4651 u48 48) u112 112) u114 114),(R Z5730 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6829 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1692 65),(R Z3092 u64 64),(R (R Z4960 u91 91) u114 114)⟩,⟨⟨(R u65 Z427 65),(R Z6969 u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1921 u102 102) u117 117),Z3579,(R Z5256 u86 86)⟩,⟨⟨(R u71 Z751 71),Z7293,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2240 u99 99),Z3841,(R Z5561 u93 93)⟩,⟨⟨(R u71 Z1158 71),Z7627,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2623,(R (R Z4772 u76 76) u86 86),(R (R (R Z5770 u48 48) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5845 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7763 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2741 u54 54) u61 61),(R Z4829 u76 76)⟩,⟨⟨(R u7 Z305 7),(R (R Z6867 u99 99) u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1770,Z3352,(R Z5004 u102 102)⟩,⟨⟨Z551,(R Z7069 u74 74),Z551,Z551⟩,(R u71 Z2019 71),Z3645,(R (R Z5301 u86 86) u114 114)⟩,⟨⟨(R u65 Z851 65),(R (R Z7459 u31 31) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2292 u76 76),Z3883,(R (R Z5625 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6746 u74 74) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1473 u31 31) u61 61),Z7808,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u57 Z2941 57),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u71 Z332 71),(R Z6893 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1827,Z3424,(R (R (R Z5036 u48 48) u112 112) u114 114)⟩,⟨⟨(R Z649 u93 93),(R (R (R Z7156 u74 74) u99 99) u116 116),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u121 Z2126 121),Z3713,(R (R (R Z5481 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z974 20),(R (R Z7529 u28 28) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u62 Z2367 62),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z5688 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6795,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1637,(R u57 Z3020 57),(R Z4927 u86 86)⟩,⟨⟨(R u71 Z364 71),Z6932,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1865 u99 99) u116 116),Z3510,(R (R (R Z5229 u86 86) u93 93) u114 114)⟩,⟨⟨(R u7 Z716 7),Z7224,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2196,Z3782,(R Z5522 u93 93)⟩,⟨⟨Z1077,(R Z7594 u28 28),Z1077,Z1077⟩,(R u57 Z2516 57),(R (R Z4666 u48 48) u112 112),(R (R (R Z5736 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6841 u28 28) u99 99),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1723,Z3107,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨Z453,Z6988,Z453,Z453⟩,Z1931,Z3594,(R Z5268 u86 86)⟩,⟨⟨(R Z780 u48 48),(R Z7300 u99 99),(R Z780 u48 48),(R Z780 u48 48)⟩,Z2245,Z3860,(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117)⟩,⟨⟨(R u71 Z1167 71),(R (R Z7643 u28 28) u31 31),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2657,(R (R (R (R Z4777 u48 48) u76 76) u86 86) u112 112),(R Z5790 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6441 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7772 u31 31),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u63 Z2843 63),(R Z4840 u76 76)⟩,⟨⟨(R u71 Z318 71),(R Z6876 u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1789,Z3373,(R Z5010 u102 102)⟩,⟨⟨Z559,(R Z7077 u74 74),Z559,Z559⟩,(R Z2053 u56 56),Z3661,(R Z5435 u91 91)⟩,⟨⟨Z864,(R Z7486 u116 116),Z864,Z864⟩,Z2299,(R (R Z3990 u76 76) u91 91),(R (R (R Z5632 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6757 u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 Z1515 62),(R Z7824 u99 99),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u121 Z2955 121),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u7 Z336 7),(R Z6897 u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1831,Z3434,(R Z5045 u114 114)⟩,⟨⟨Z653,Z7176,Z653,Z653⟩,Z2157,Z3725,(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114)⟩,⟨⟨(R u20 Z982 20),Z7561,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u63 Z2418 63),(R Z4490 u114 114),(R Z5696 u114 114)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z6804 u116 116),(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1654 u94 94) u128 128),(R u63 (R u57 Z3031 57) 63),(R Z4932 u86 86)⟩,⟨⟨(R u71 Z368 71),(R Z6939 u99 99),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1870 u116 116),Z3525,(R Z5235 u86 86)⟩,⟨⟨(R u71 Z736 71),(R Z7262 u31 31),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2207,Z3789,(R (R (R Z5536 u93 93) u102 102) u114 114)⟩,⟨⟨(R Z1098 u54 54),(R (R Z7598 u31 31) u99 99),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2576,(R (R Z4740 u76 76) u102 102),(R Z5757 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z6849 u31 31) u99 99),Z247,Z247⟩,Z1732,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4973 u93 93) u114 114)⟩,⟨⟨Z493,(R Z7040 u74 74),Z493,Z493⟩,(R u7 Z1986 7),Z3614,(R Z5275 u86 86)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z7322 u28 28),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,Z2252,Z3866,(R (R Z5575 u93 93) u114 114)⟩,⟨⟨(R u71 Z1174 71),Z7708,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2663 u99 99) u116 116),(R (R Z4801 u76 76) u91 91),(R (R Z5800 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5819 u48 48) u112 112) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 Z1217 120),(R (R Z7736 u28 28) u31 31),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u20 Z2675 20),(R (R Z4811 u76 76) u91 91)⟩,⟨⟨Z272,(R Z6856 u99 99),Z272,Z272⟩,(R (R Z1759 u102 102) u114 114),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4983⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z7055 u74 74),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u7 Z1995 7),Z3620,(R (R Z5286 u86 86) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z7414 u31 31),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2264 u48 48),Z3876,(R Z5600 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6732 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z7789 u31 31) u116 116),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u120 (R u118 Z2907 118) 120),(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z324 71),(R Z6885 u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1820,Z3384,Z5021⟩,⟨⟨Z599,(R (R Z7098 u31 31) u74 74),Z599,Z599⟩,(R u57 Z2086 57),Z3690,(R (R (R Z5458 u91 91) u102 102) u114 114)⟩,⟨⟨(R u20 Z926 20),(R Z7499 u116 116),(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4096 u48 48) u112 112),(R (R (R Z5656 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6772 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z7846 u116 116),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,(R u121 Z2963 121),(R (R Z4889 u76 76) u114 114)⟩,⟨⟨(R u7 Z341 7),Z6918,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1836,Z3446,(R (R (R Z5216 u86 86) u91 91) u114 114)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z7198,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R (R Z2183 u110 110) u122 122),Z3752,(R (R (R Z5495 u91 91) u114 114) u117 117)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z7586 u116 116),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R Z2449 u112 112),Z4602,(R (R (R Z5725 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6815,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u1 Z1663 1),(R u121 Z3058 121),(R Z4956 u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z6957 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1897,Z3574,(R Z5248 u86 86)⟩,⟨⟨(R u71 Z746 71),(R Z7285 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2237 u99 99),Z3830,(R Z5557 u93 93)⟩,⟨⟨(R u7 Z1139 7),(R Z7613 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2613,(R (R Z4747 u76 76) u117 117),(R Z5764 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u20 Z2686 20),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z6864 u99 99),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R (R Z1763 u102 102) u114 114),Z3339,(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z547,(R Z7063 u74 74),Z547,Z547⟩,(R u71 Z2012 71),Z3641,(R (R (R Z5296 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z7451 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2282,Z3880,Z5609⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6741 u74 74) u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z7798 u99 99),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u57 Z2936 57),(R Z4866 u76 76)⟩,⟨⟨(R u71 Z329 71),(R Z6889 u74 74),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1824,Z3413,(R Z5030 u114 114)⟩,⟨⟨Z632,(R (R (R Z7143 u31 31) u74 74) u116 116),Z632,Z632⟩,(R u121 Z2117 121),Z3707,(R Z5473 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z7513 u31 31),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u62 Z2356 62),(R (R (R Z4228 u48 48) u86 86) u112 112),(R (R Z5673 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6790,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1606,(R u62 (R u57 Z2971 57) 62),(R Z4924 u86 86)⟩,⟨⟨(R u71 Z361 71),(R Z6925 u99 99),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1857,Z3471,(R (R Z5225 u86 86) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z7217 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2188 u74 74) u110 110) u122 122),Z3776,(R (R (R Z5514 u48 48) u93 93) u112 112)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),(R Z7591 u28 28),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R Z2453 u127 127),(R (R Z4654 u48 48) u112 112),(R (R (R (R Z5732 u48 48) u102 102) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6830 u31 31),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1694 65),(R (R Z3093 u28 28) u64 64),(R Z4964 u91 91)⟩,⟨⟨(R u65 Z428 65),(R Z6973 u31 31),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1922 u102 102) u117 117),Z3589,(R (R Z5260 u86 86) u102 102)⟩,⟨⟨Z758,Z7294,Z758,Z758⟩,(R Z2241 u99 99),Z3854,(R Z5564 u93 93)⟩,⟨⟨(R u71 Z1161 71),(R Z7628 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2635,(R (R Z4774 u76 76) u86 86),(R (R Z5772 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5848 u48 48) u112 112) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7766 u28 28) u116 116),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4831 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z306 7),(R Z6872 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1773,Z3353,(R (R (R Z5005 u48 48) u102 102) u112 112)⟩,⟨⟨Z553,(R Z7070 u74 74),Z553,Z553⟩,(R u71 Z2023 71),Z3647,(R (R Z5423 u91 91) u93 93)⟩,⟨⟨(R u65 Z853 65),Z7463,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2293 u76 76) u112 112),Z3884,(R Z5626 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6749,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 Z1504 62),(R Z7810 u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u57 Z2945 57),(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z333 71),(R (R Z6894 u74 74) u99 99),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1828,Z3425,(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R Z650 u93 93),(R Z7158 u74 74),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u121 Z2128 121),Z3715,(R (R Z5482 u91 91) u114 114)⟩,⟨⟨(R u20 Z976 20),(R Z7531 u31 31),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u62 Z2368 62),(R Z4470 u102 102),(R (R (R Z5689 u48 48) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6796 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1638,(R u57 Z3022 57),(R Z4928 u86 86)⟩,⟨⟨(R u71 Z365 71),Z6933,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1867 u99 99) u116 116),Z3515,(R (R Z5230 u86 86) u93 93)⟩,⟨⟨(R u7 Z720 7),(R Z7236 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2198,Z3783,(R (R (R Z5525 u48 48) u93 93) u112 112)⟩,⟨⟨Z1079,(R (R Z7595 u28 28) u116 116),Z1079,Z1079⟩,(R u57 Z2518 57),(R (R Z4680 u114 114) u117 117),(R (R Z5738 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6845 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1724,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4969 u93 93)⟩,⟨⟨(R Z461 u26 26),(R (R Z6992 u28 28) u31 31),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1937,Z3595,(R Z5269 u86 86)⟩,⟨⟨(R Z783 u48 48),Z7302,(R Z783 u48 48),(R Z783 u48 48)⟩,Z2246,Z3861,(R (R (R Z5570 u48 48) u93 93) u112 112)⟩,⟨⟨(R u71 Z1169 71),(R (R Z7688 u28 28) u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2660 u99 99) u116 116),(R (R (R Z4778 u76 76) u86 86) u114 114),Z5794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6713 u74 74),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z7774 u31 31) u116 116),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R Z2848 u56 56),(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z319 71),Z6878,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1790,Z3375,Z5012⟩,⟨⟨Z561,(R Z7078 u74 74),Z561,Z561⟩,(R (R Z2055 u48 48) u56 56),Z3663,(R (R (R Z5436 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z876 20),Z7490,(R u20 Z876 20),(R u20 Z876 20)⟩,Z2310,(R Z4002 u76 76),(R (R Z5633 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u62 Z1516 62),(R (R Z7825 u99 99) u116 116),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2956 121),(R Z4881 u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z6898 u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1832,Z3439,Z5049⟩,⟨⟨Z654,(R Z7179 u31 31),Z654,Z654⟩,Z2159,Z3727,(R (R (R Z5489 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z983 20),(R Z7562 u116 116),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2423 u48 48),(R (R Z4530 u102 102) u114 114),Z5700⟩⟩,⟨⟨⟨Z163,Z6807,Z163,Z163⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z3033 57),(R (R Z4933 u86 86) u117 117)⟩,⟨⟨(R u71 Z369 71),Z6941,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1871,Z3528,(R Z5239 u86 86)⟩,⟨⟨(R u71 Z739 71),(R (R Z7263 u31 31) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2212,Z3806,(R (R (R Z5544 u48 48) u93 93) u112 112)⟩,⟨⟨(R Z1102 u54 54),(R Z7600 u31 31),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2581 u54 54),(R Z4741 u76 76),Z5759⟩⟩,⟨⟨⟨Z267,(R Z6851 u31 31),Z267,Z267⟩,Z1734,(R u62 Z3189 62),(R Z4974 u93 93)⟩,⟨⟨Z503,(R (R Z7044 u31 31) u74 74),Z503,Z503⟩,(R u7 Z1987 7),Z3615,(R Z5277 u86 86)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z7367 u31 31),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,Z2256,Z3868,(R Z5587 u102 102)⟩,⟨⟨(R u71 Z1175 71),Z7723,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2664 u99 99) u116 116),(R (R Z4805 u76 76) u91 91),(R (R Z5803 u114 114) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5821 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 Z1228 120),(R (R Z7737 u28 28) u31 31),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u20 Z2676 20),(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R Z294 u86 86),Z6858,(R Z294 u86 86),(R Z294 u86 86)⟩,(R Z1760 u102 102),Z3319,(R Z4987 u117 117)⟩,⟨⟨(R Z541 u76 76),(R Z7056 u74 74),(R Z541 u76 76),(R Z541 u76 76)⟩,(R u7 Z1996 7),Z3632,(R Z5287 u86 86)⟩,⟨⟨(R u1 Z830 1),(R Z7416 u99 99),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2270,Z3877,(R (R (R Z5601 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6733 u74 74),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z7791 u31 31),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u120 Z2914 120),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨(R u71 Z326 71),(R Z6886 u74 74),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1821,Z3385,(R (R Z5022 u48 48) u112 112)⟩,⟨⟨Z609,(R (R (R Z7128 u28 28) u31 31) u74 74),Z609,Z609⟩,(R u57 Z2095 57),Z3691,(R Z5465 u91 91)⟩,⟨⟨Z956,(R Z7503 u31 31),Z956,Z956⟩,(R (R Z2344 u110 110) u125 125),(R Z4108 u117 117),(R Z5658 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6777 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7849 u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4892 u76 76) u114 114)⟩,⟨⟨(R u7 Z342 7),Z6919,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1837,Z3449,(R (R Z5220 u86 86) u91 91)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z7199,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3756,(R (R Z5497 u91 91) u114 114)⟩,⟨⟨Z1030,(R (R Z7588 u28 28) u31 31),Z1030,Z1030⟩,(R (R Z2450 u112 112) u127 127),(R Z4636 u117 117),(R (R Z5726 u102 102) u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6816 u116 116),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u1 Z1666 1),(R (R Z3069 u91 91) u127 127),(R Z4958 u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z6961 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1919 u102 102),Z3575,(R Z5249 u86 86)⟩,⟨⟨(R u71 Z748 71),(R Z7288 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2238,Z3833,(R (R (R Z5559 u48 48) u93 93) u112 112)⟩,⟨⟨(R u7 Z1145 7),(R Z7615 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2619,(R Z4749 u76 76),(R (R (R Z5768 u48 48) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1250 57),(R (R Z7753 u28 28) u99 99),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2732,(R Z4826 u76 76)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z6865 u99 99),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R (R Z1764 u102 102) u114 114),Z3341,(R Z4998 u117 117)⟩,⟨⟨Z548,(R Z7064 u74 74),Z548,Z548⟩,(R u71 Z2013 71),Z3642,(R (R Z5298 u86 86) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z7457 u31 31),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2290 u76 76) u112 112),Z3881,(R (R Z5610 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6744 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z7799 u99 99),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u57 Z2937 57),(R (R (R Z4869 u48 48) u76 76) u112 112)⟩,⟨⟨(R u71 Z330 71),(R Z6890 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1825,Z3415,Z5031⟩,⟨⟨(R Z646 u93 93),(R (R Z7145 u74 74) u99 99),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u121 Z2119 121),Z3708,(R (R (R Z5474 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z971 20),Z7518,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u62 Z2358 62),(R (R (R Z4342 u48 48) u91 91) u112 112),(R (R Z5680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6791 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3018,(R Z4925 u86 86)⟩,⟨⟨(R u71 Z362 71),Z6927,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1859,Z3472,(R (R Z5227 u86 86) u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z7220 u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2189,Z3778,(R (R Z5515 u93 93) u114 114)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z7592 u28 28),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,(R u57 Z2509 57),(R (R Z4655 u48 48) u112 112),(R (R (R Z5733 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6837 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1695 65),(R (R Z3094 u28 28) u64 64),(R Z4966 u93 93)⟩,⟨⟨(R u65 Z430 65),Z6978,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1925,Z3591,(R (R (R (R Z5261 u48 48) u86 86) u102 102) u112 112)⟩,⟨⟨Z770,Z7295,Z770,Z770⟩,Z2242,Z3858,(R (R (R (R Z5566 u48 48) u93 93) u112 112) u114 114)⟩,⟨⟨(R u71 Z1163 71),(R Z7634 u31 31),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2637,(R (R Z4775 u76 76) u86 86),(R Z5774 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5855 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1316 90),(R (R Z7769 u31 31) u99 99),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2825,(R (R Z4832 u76 76) u114 114)⟩,⟨⟨(R u7 Z315 7),Z6874,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1787,Z3355,(R (R Z5006 u102 102) u114 114)⟩,⟨⟨Z555,(R (R Z7073 u31 31) u74 74),Z555,Z555⟩,Z2030,Z3649,(R (R (R (R Z5424 u48 48) u91 91) u93 93) u112 112)⟩,⟨⟨(R u65 Z854 65),(R (R Z7472 u99 99) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2294 u76 76) u112 112),Z3886,Z5627⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6751,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 Z1509 62),(R Z7813 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2946 57),(R (R Z4877 u76 76) u114 114)⟩,⟨⟨Z334,(R Z6895 u74 74),Z334,Z334⟩,Z1829,Z3427,(R (R (R Z5038 u48 48) u112 112) u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z7165 u74 74) u116 116),(R Z651 u93 93),(R Z651 u93 93)⟩,Z2136,Z3716,(R Z5483 u91 91)⟩,⟨⟨(R u20 Z977 20),(R (R Z7532 u31 31) u99 99),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2401,Z4474,(R (R Z5691 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6797 u31 31),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1640,(R u63 (R u57 Z3029 57) 63),(R Z4929 u86 86)⟩,⟨⟨(R u71 Z366 71),Z6934,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1868 u99 99) u116 116),Z3517,(R (R (R Z5231 u86 86) u93 93) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z7254 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2200,Z3786,(R (R Z5526 u93 93) u114 114)⟩,⟨⟨Z1082,(R Z7596 u28 28),Z1082,Z1082⟩,(R u121 Z2547 121),(R (R Z4734 u76 76) u86 86),(R (R (R Z5739 u102 102) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6846 u28 28) u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1726,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4971 u93 93)⟩,⟨⟨Z462,(R (R Z7007 u31 31) u116 116),Z462,Z462⟩,(R u7 Z1981 7),Z3596,(R (R (R Z5270 u48 48) u86 86) u112 112)⟩,⟨⟨Z787,Z7303,Z787,Z787⟩,Z2250,Z3862,(R (R Z5572 u93 93) u114 114)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7695 u28 28) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2661 u116 116),(R (R (R Z4780 u76 76) u86 86) u117 117),(R (R (R Z5796 u48 48) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z7777 u31 31) u99 99),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u120 Z2857 120),(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112)⟩,⟨⟨(R u71 Z320 71),(R Z6879 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1791,Z3376,Z5013⟩,⟨⟨Z564,(R (R Z7080 u74 74) u116 116),Z564,Z564⟩,(R u120 Z2062 120),Z3665,(R (R (R Z5447 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z877 20),(R Z7491 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2316 u61 61),(R Z4014 u76 76),(R (R (R Z5634 u48 48) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 Z1520 62),(R (R Z7828 u99 99) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2957 121),(R (R (R (R Z4883 u48 48) u76 76) u112 112) u114 114)⟩,⟨⟨(R u7 Z338 7),(R (R Z6899 u74 74) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1833,Z3441,(R (R (R Z5208 u86 86) u91 91) u93 93)⟩,⟨⟨Z657,(R Z7186 u116 116),Z657,Z657⟩,Z2160,Z3733,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u117 117)⟩,⟨⟨(R u20 Z986 20),(R Z7568 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2438,(R (R Z4540 u102 102) u117 117),(R (R (R Z5710 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6808 u28 28),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z3034 57),(R Z4935 u86 86)⟩,⟨⟨(R u71 Z370 71),Z6942,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1879,Z3531,(R (R (R Z5240 u48 48) u86 86) u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z7273 u99 99),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2221,Z3823,(R (R Z5547 u93 93) u117 117)⟩,⟨⟨Z1129,(R Z7601 u31 31),Z1129,Z1129⟩,(R Z2582 u54 54),(R Z4743 u76 76),(R (R Z5761 u48 48) u112 112)⟩⟩,⟨⟨⟨Z268,(R Z6852 u31 31),Z268,Z268⟩,Z1735,(R u62 Z3193 62),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z509,(R Z7049 u74 74),Z509,Z509⟩,(R u7 Z1990 7),Z3616,(R (R (R Z5278 u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z7378 u99 99),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,Z2257,Z3873,Z5588⟩,⟨⟨Z1182,(R Z7728 u116 116),Z1182,Z1182⟩,(R Z2665 u99 99),(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),(R Z5805 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5823 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z7739 u28 28) u31 31) u116 116),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R u20 Z2681 20),(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112)⟩,⟨⟨(R Z295 u102 102),Z6859,(R Z295 u102 102),(R Z295 u102 102)⟩,(R (R Z1761 u102 102) u114 114),Z3321,Z4992⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z7059 u31 31) u74 74),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,(R u7 Z1997 7),Z3633,(R (R Z5288 u86 86) u117 117)⟩,⟨⟨(R u65 Z840 65),Z7420,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2271,Z3878,(R (R Z5602 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6739 u31 31) u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1433 90),(R (R Z7792 u31 31) u116 116),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u120 (R u118 Z2920 118) 120),(R Z4863 u76 76)⟩,⟨⟨(R u71 Z327 71),(R Z6887 u74 74),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1822,Z3390,Z5027⟩,⟨⟨Z621,(R (R Z7141 u31 31) u74 74),Z621,Z621⟩,(R u121 Z2112 121),Z3692,(R (R (R Z5466 u48 48) u91 91) u112 112)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7508,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R (R Z2346 u110 110) u125 125),(R (R (R Z4226 u48 48) u86 86) u112 112),(R (R Z5665 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6786 u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1604 u91 91) u127 127),(R u62 (R u57 Z2966 57) 62),(R (R Z4922 u86 86) u91 91)⟩,⟨⟨(R u7 Z343 7),Z6920,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1838,Z3469,(R (R Z5223 u86 86) u93 93)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7200 u116 116),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R (R Z2186 u74 74) u122 122),Z3763,(R Z5509 u93 93)⟩,⟨⟨Z1032,(R Z7589 u28 28),Z1032,Z1032⟩,(R (R Z2451 u112 112) u127 127),(R (R (R Z4650 u48 48) u112 112) u114 114),(R Z5727 u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6825,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u1 Z1672 1),Z3071,(R (R (R Z4959 u48 48) u91 91) u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z6962 u31 31),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1920 u102 102) u117 117),Z3577,(R (R Z5254 u86 86) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z7290 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2239 u99 99),Z3835,(R (R Z5560 u93 93) u114 114)⟩,⟨⟨(R u7 Z1148 7),Z7623,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2620,(R (R (R Z4770 u76 76) u86 86) u93 93),(R (R Z5769 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5841 u48 48) u112 112) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1251 57),(R Z7760 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2735,(R Z4828 u76 76)⟩,⟨⟨(R u7 Z304 7),(R Z6866 u99 99),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1768,Z3351,Z5000⟩,⟨⟨Z550,(R Z7068 u74 74),Z550,Z550⟩,(R u71 Z2018 71),Z3644,(R (R (R Z5299 u86 86) u114 114) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z7458 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2291 u76 76) u112 112),Z3882,(R (R Z5618 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6745 u74 74),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z7801 u99 99) u116 116),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u57 Z2940 57),(R (R Z4870 u76 76) u114 114)⟩,⟨⟨(R u71 Z331 71),(R (R Z6892 u31 31) u74 74),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1826,Z3422,Z5034⟩,⟨⟨Z647,(R (R Z7150 u74 74) u116 116),Z647,Z647⟩,(R u121 Z2121 121),Z3712,(R Z5479 u91 91)⟩,⟨⟨(R u20 Z973 20),(R Z7520 u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u62 Z2365 62),(R Z4350 u91 91),(R (R (R Z5687 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u63 (R u57 Z3019 57) 63),(R (R Z4926 u86 86) u102 102)⟩,⟨⟨(R u71 Z363 71),Z6928,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1862,Z3475,(R (R (R (R Z5228 u48 48) u86 86) u93 93) u112 112)⟩,⟨⟨(R u7 Z714 7),Z7223,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2194,Z3780,(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z7593 u28 28),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,(R u57 Z2512 57),(R (R (R Z4659 u48 48) u112 112) u117 117),(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6839 u28 28) u31 31),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1712,(R (R Z3097 u28 28) u64 64),(R Z4967 u93 93)⟩,⟨⟨(R Z436 u74 74),(R Z6983 u31 31),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1928,Z3593,(R (R (R Z5264 u86 86) u102 102) u117 117)⟩,⟨⟨Z779,(R Z7298 u31 31),Z779,Z779⟩,Z2244,Z3859,(R (R (R Z5567 u48 48) u93 93) u112 112)⟩,⟨⟨(R u71 Z1165 71),Z7639,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2652,(R (R Z4776 u76 76) u86 86),(R Z5777 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5858 u114 114) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7771 u31 31),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u63 Z2836 63),(R Z4839 u76 76)⟩,⟨⟨(R u7 Z317 7),Z6875,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1788,Z3359,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨Z557,(R (R Z7075 u74 74) u99 99),Z557,Z557⟩,(R Z2052 u48 48),Z3651,(R (R (R Z5425 u91 91) u93 93) u114 114)⟩,⟨⟨(R u65 Z856 65),(R Z7481 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2295,(R Z3976 u76 76),(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6755 u31 31),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u62 Z1510 62),(R Z7823 u99 99),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R u57 Z2948 57) u61 61),(R Z4878 u76 76)⟩,⟨⟨(R u7 Z335 7),(R Z6896 u74 74),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1830,Z3430,(R (R Z5040 u48 48) u112 112)⟩,⟨⟨Z652,(R (R Z7168 u74 74) u116 116),Z652,Z652⟩,Z2151,Z3719,(R Z5486 u91 91)⟩,⟨⟨(R u20 Z980 20),(R (R Z7537 u31 31) u116 116),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u63 Z2413 63),(R (R Z4486 u48 48) u112 112),(R Z5693 u114 114)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6803,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1649,(R u63 (R u57 Z3030 57) 63),(R (R Z4931 u86 86) u114 114)⟩,⟨⟨(R u71 Z367 71),(R Z6937 u31 31),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1869 u99 99) u116 116),Z3522,(R (R Z5233 u86 86) u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z7261 u31 31),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2202,Z3787,(R (R (R (R Z5535 u48 48) u93 93) u102 102) u112 112)⟩,⟨⟨Z1088,(R Z7597 u31 31),Z1088,Z1088⟩,(R u121 Z2548 121),(R Z4739 u76 76),(R (R Z5754 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6848 u31 31),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1729,(R (R Z3120 u122 122) u128 128),(R (R (R Z4972 u48 48) u93 93) u112 112)⟩,⟨⟨(R Z464 u26 26),(R Z7038 u74 74),(R Z464 u26 26),(R Z464 u26 26)⟩,(R u7 Z1984 7),Z3613,(R (R Z5273 u86 86) u117 117)⟩,⟨⟨Z798,(R Z7305 u116 116),Z798,Z798⟩,Z2251,Z3864,(R (R (R Z5573 u93 93) u114 114) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7703 u31 31) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2662 u99 99) u116 116),(R (R Z4782 u76 76) u86 86),(R (R Z5797 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z7778 u31 31) u99 99),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,(R u120 Z2858 120),(R (R Z4854 u76 76) u102 102)⟩,⟨⟨(R u71 Z321 71),(R Z6881 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1818,Z3380,(R (R Z5014 u48 48) u112 112)⟩,⟨⟨(R Z571 u28 28),(R (R Z7086 u31 31) u74 74),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z2078 u102 102) u112 112),Z3670,(R (R Z5456 u91 91) u102 102)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z7492 u31 31),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,(R Z2318 u61 61),(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z5638 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6762 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z7830 u99 99) u116 116),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,(R u121 Z2961 121),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨(R u7 Z339 7),(R Z6900 u74 74),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1834,Z3443,(R (R Z5214 u86 86) u91 91)⟩,⟨⟨Z663,Z7189,Z663,Z663⟩,Z2162,Z3737,(R (R (R Z5492 u48 48) u91 91) u112 112)⟩,⟨⟨(R u20 Z989 20),(R Z7578 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2440,(R (R Z4562 u48 48) u112 112),(R Z5712 u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6809 u31 31),(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z3046 121),(R (R Z4952 u91 91) u93 93)⟩,⟨⟨Z387,(R Z6950 u31 31),Z387,Z387⟩,Z1893,Z3534,(R (R Z5241 u86 86) u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z7275 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2222,Z3824,(R Z5549 u93 93)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7603 u31 31) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2585 u54 54),(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z5762 u114 114)⟩⟩,⟨⟨⟨Z269,(R Z6853 u31 31),Z269,Z269⟩,Z1740,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z4977 u93 93)⟩,⟨⟨Z512,(R (R Z7051 u74 74) u116 116),Z512,Z512⟩,(R u7 Z1992 7),Z3617,(R Z5283 u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z7381 u99 99) u116 116),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,Z2258,Z3874,Z5589⟩,⟨⟨(R u20 Z1187 20),(R (R Z7733 u28 28) u31 31),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2668,(R (R (R Z4807 u76 76) u91 91) u114 114),(R (R (R Z5817 u48 48) u112 112) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16327 ok16327)
