import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s24983 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1117024658043895920) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 1144034160575987798) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 972886377069412422) (lf 40136939708425) (lf 40136939708425)) (lf 17114734831)) (node (node (lf 80999653353768227677749252) (lf 7379562415175108132908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8781325793804024987656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 53331750395977) (lf 1121531563521802424)) (node (node (lf 46732801187861) (lf 9371954894725486215220) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 972878683977744396) (lf 16711688377) (lf 16711688377)) (lf 123709622493385) (lf 3293511)) (node (node (lf 14966841503) (lf 8486457146985404858440) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 972878684917268506) (lf 869299194305118368) (lf 869299194305118368)) (lf 15504023779) (lf 1026926274868150283))) (node (node (node (lf 1335443) (lf 1026919677798285340) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 8486511200076538052698) (lf 12550758563) (lf 12550758563)) (lf 118760746303624) (lf 62129789599792)) (node (node (lf 1695889) (lf 8265123224305089069100) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 91268592222216) (lf 3557187619) (lf 3557187619)) (lf 14295916739) (lf 140204243271870)) (node (node (lf 2214780937) (lf 9150539925943575281722) (lf 2214780937) (lf 2214780937)) (node (lf 855787295844155546) (lf 6272613642368306118676) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610245066955) (lf 98965375057948)) (node (node (lf 123158188531856) (lf 8412724213885960978504) (lf 123158188531856) (lf 123158188531856)) (node (lf 8338874188302428700867) (lf 7305793446681575456800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1099008066820260036) (lf 1117002666804314119))) (node (node (node (lf 10000375941) (lf 1026930672914726940) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 9150621013826612281444) (lf 103915460010125) (lf 103915460010125)) (lf 42336231399437) (lf 2007251)) (node (node (lf 2214731785) (lf 7822320306140008218676) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 882780299124572168) (lf 99517816152213) (lf 99517816152213)) (lf 9002984002601856041108) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 8043681241621995257920) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 909828289731313684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 69825364451415) (lf 1080958476085461003)) (node (node (lf 55528894275619) (lf 9150539935839179931724) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 107763548586026) (lf 125907840344261) (lf 125907840344261)) (lf 1108012517094375590) (lf 119855827861590))) (node (node (node (lf 9740205138888510980100) (lf 1026940568519524380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 5903624711100845686792) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 8523800679)) (node (node (lf 10134659219) (lf 9150539922645040398388) (lf 10134659219) (lf 10134659219)) (node (lf 16577454231) (lf 130851011411976) (lf 16577454231) (lf 16577454231)) (lf 53332287348809) (lf 3227943)) (node (node (lf 2214846491) (lf 9150593972437638709312) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7969714098252183502870) (lf 35738356162593) (lf 35738356162593)) (lf 53332622901328) (lf 1035926877187244043)) (node (node (lf 15369281669) (lf 1144030862041071700) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 14497022040) (lf 56630687899719) (lf 56630687899719)) (lf 1974509) (lf 1117012562409111563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050653854679160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275492) (lf 1117015860944044118) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852101) (lf 130855172161606) (lf 48933703852101) (lf 48933703852101)) (lf 140203907735727)) (node (node (lf 112711552868493) (lf 7822320301741961707564) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460911) (lf 7305604282303086018568) (lf 12953460911) (lf 12953460911)) (lf 53331750395921) (lf 1941693)) (node (node (lf 116558232961156) (lf 9372062981116543303732) (lf 116558232961156) (lf 116558232961156)) (node (lf 34088820293674) (lf 104463000387596) (lf 34088820293674) (lf 34088820293674)) (lf 1117015867454554312) (lf 3211601)) (node (node (lf 6509830173) (lf 981894675970048072) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 111061009776666) (lf 4765294659) (lf 4765294659)) (lf 1892579) (lf 1116998268757737483))) (node (node (node (lf 872488965) (lf 900822184887795740) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8855464095949909688410) (lf 26941055131661) (lf 26941055131661)) (lf 50032947060803) (lf 132507124990128)) (node (node (lf 1302663) (lf 9150566939844758159404) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 891813890416492552) (lf 12148170915) (lf 12148170915)) (lf 981901281160872082) (lf 3187075)) (node (node (lf 5972959253) (lf 1116994970223034426) (lf 5972959253) (lf 5972959253)) (node (lf 12685107381) (lf 7305631310497920057364) (lf 12685107381) (lf 12685107381)) (lf 122060489244874) (lf 126450682527755)) (node (node (lf 2886000675) (lf 9371954905720602493000) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 8191327234213792120864) (lf 46734412161093) (lf 46734412161093)) (lf 1099008066820014244) (lf 1144024265575612488))) (node (node (node (lf 13221666949) (lf 954875276826345500) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 9372063008604333998182) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 42336164282380) (lf 1859795)) (node (node (lf 5436088337) (lf 8486403092794760036404) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 891787498379329544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 65427317923927) (lf 3326223)) (node (node (lf 981871590588432522) (lf 8855337980866691924032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117051) (lf 12349243412) (lf 140200686117051) (lf 140200686117051)) (lf 123710025195679) (lf 1116987274916986924)) (node (node (lf 55528894275589) (lf 9150566957436944203852) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 12349472816) (lf 125908377247941) (lf 125908377247941)) (lf 16040960203) (lf 126452897726550))) (node (node (node (lf 900799099506311300) (lf 1117015860944044060) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 8191020976244990836744) (lf 16040468655) (lf 16040468655)) (lf 6375989323) (lf 16712130791)) (node (node (lf 10403111059) (lf 1026919677798563892) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270038) (lf 81373255860236) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 5973401673) (lf 3260715)) (node (node (lf 4228112411) (lf 9372062987713613070400) (lf 4228112411) (lf 4228112411)) (node (lf 35738289045536) (lf 891813891356016662) (lf 35738289045536) (lf 35738289045536)) (lf 123710025179297) (lf 1116991671687872523)) (node (node (lf 1324083581831888902) (lf 9371927890719907987540) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98531217785703672605851654) (lf 107764890763326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 1117015860944044039)))) (node (node (node (node (lf 1335429) (lf 94563771711516) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 1144039658134208598) (lf 101166882259080) (lf 101166882259080)) (node (lf 396360752573235268) (lf 15972810832) (lf 396360752573235268) (lf 396360752573235268)) (lf 17114718415)) (node (node (lf 7527046280383705464964) (lf 918828887755554860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 720650712538939400) (lf 16174686381) (lf 16174686381)) (lf 101553901283135817486237712) (lf 69826908110942)) (node (node (lf 1237015) (lf 7822320309438543102010) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 675621313334919188) (lf 105016045559979) (lf 105016045559979)) (lf 136354476007624) (lf 3285391)) (node (node (lf 6510092321) (lf 1080973869248593992) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 96767761055776) (lf 13624713411) (lf 13624713411)) (lf 1859747) (lf 954873081494143048))) (node (node (node (lf 1409392645) (lf 981890277923356700) (lf 1409392645) (lf 1409392645)) (node (lf 26391299309580) (lf 9150666044325327929434) (lf 26391299309580) (lf 26391299309580)) (lf 14698520779) (lf 974947)) (node (node (lf 1695903) (lf 9150620983040286703660) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 999900281473581064) (lf 1466515) (lf 1466515)) (lf 48384216547348) (lf 3318163)) (node (node (lf 48380659269640) (lf 9150593969139103825978) (lf 48380659269640) (lf 48380659269640)) (node (lf 12685058221) (lf 8191075026037589147668) (lf 12685058221) (lf 12685058221)) (lf 1826911) (lf 136348770959388)) (node (node (lf 12013838499) (lf 8855473093253559795784) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150469) (lf 12349374500) (lf 55530505150469) (lf 55530505150469)) (lf 531485236082262086) (lf 1117004865827602443))) (node (node (node (lf 188423) (lf 1026937269984591900) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 16442933274) (lf 1433647) (lf 1433647)) (lf 130305886822541) (lf 2040053)) (node (node (lf 11879456909) (lf 918833285802065972) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 8781541966586139164680) (lf 12819308711) (lf 12819308711)) (lf 4353854988144777773126) (lf 3293467)) (node (node (lf 18143888236565) (lf 9150539929242110165056) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 108861583835156) (lf 12819325087) (lf 12819325087)) (lf 140202699612319) (lf 918833285130780683)) (node (node (lf 12148056227) (lf 9371981929517390020684) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 972881985465417790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040878251) (lf 136347495612427))) (node (node (node (lf 614411) (lf 1117024657037197340) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 828744803935240200) (lf 16040452263) (lf 16040452263)) (lf 16040714443) (lf 2023655)) (node (node (lf 14161240211) (lf 1144013269855027252) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 828747003226963980) (lf 12953526453) (lf 12953526453)) (lf 6510288981) (lf 3277119)) (node (node (lf 10805829783) (lf 8412634141893413404744) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 12349259798) (lf 106115691421857) (lf 106115691421857)) (lf 123709958062240) (lf 1116994971229945914)) (node (node (lf 1433767) (lf 9150621005030519259220) (lf 1433767) (lf 1433767)) (node (lf 927851487757353094) (lf 891820483728162884) (lf 927851487757353094) (lf 927851487757353094)) (lf 15906676909) (lf 1117018059967332363)))) (node (node (node (node (lf 1597575) (lf 1144008871808172060) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 1117024657037197398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 118760746303684) (lf 1974385)) (node (node (lf 1187979) (lf 9371900847131911159852) (lf 1187979) (lf 1187979)) (node (lf 16174686353) (lf 7231862342004387381256) (lf 16174686353) (lf 16174686353)) (lf 6107603027) (lf 140204310388927)) (node (node (lf 86871553228934) (lf 8486403096093294919738) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 828747003763834900) (lf 105015911211163) (lf 105015911211163)) (lf 51683154083914) (lf 3219847)) (node (node (lf 105563922088080) (lf 8412697192288196706376) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161600707) (lf 972878685319921696) (lf 14161600707) (lf 14161600707)) (lf 55531914428452) (lf 1026930672914726923))) (node (node (node (lf 9463472261) (lf 954873077803057180) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 9150621011627589025888) (lf 103915728511147) (lf 103915728511147)) (lf 8043708269824413548682) (lf 811059)) (node (node (lf 1140957193) (lf 9150422829054728552500) (lf 1140957193) (lf 1140957193)) (node (lf 3557179428) (lf 855758701360300040) (lf 3557179428) (lf 3557179428)) (lf 119311307530389) (lf 3178765)) (node (node (lf 50031738740763) (lf 9372062984415078187066) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 765693305882492948) (lf 35738356244511) (lf 35738356244511)) (lf 53332690001999) (lf 981879282806915083)) (node (node (lf 15235113123) (lf 9372062992111659581512) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 972878685991010346) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 1117009263874179079))) (node (node (node (lf 1237127) (lf 119852807929884) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 16443490398) (lf 7449485359) (lf 7449485359)) (lf 1062962225558880396) (lf 2023543)) (node (node (lf 792721505079361672) (lf 8043735278220454035508) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16577405079) (lf 9127460872) (lf 16577405079) (lf 16577405079)) (lf 53332287348821) (lf 3195173)) (node (node (lf 17594132414484) (lf 8412697187890150195264) (lf 17594132414484) (lf 17594132414484)) (node (lf 17114325167) (lf 828747003898052630) (lf 17114325167) (lf 17114325167)) (lf 1144037465621381278) (lf 98961818288139)) (node (node (lf 11611185285) (lf 1008922871206690900) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 13289062470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857723248810) (lf 1008926172627337306))) (node (node (node (lf 1663115) (lf 9150395803058917769260) (lf 1663115) (lf 1663115)) (node (lf 62126769446959) (lf 675614716265152520) (lf 62126769446959) (lf 62126769446959)) (lf 44535523156041) (lf 8121139288)) (node (node (lf 3557007381) (lf 8855419039062914973748) (lf 3557007381) (lf 3557007381)) (node (lf 16711688377) (lf 8191075021639542636556) (lf 16711688377) (lf 16711688377)) (lf 66526963769417) (lf 3342661)) (node (node (lf 12819095707) (lf 954873077937373256) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 8191327228716233981974) (lf 106115557171361) (lf 106115557171361)) (lf 6778806339) (lf 954868683179196480)) (node (node (lf 11208532105) (lf 1026940568519524438) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 972885277557784644) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897103) (lf 1117019159478976523))))) (node (node (node (node (node (lf 548869) (lf 1117024657037197323) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 1026943867054456918) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852103) (lf 13288210502) (lf 48933703852103) (lf 48933703852103)) (lf 16175194319)) (node (node (lf 81000833945388945089052676) (lf 8043645201829859950636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 6125012661583527231496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 62127843418185) (lf 136905573990584)) (node (node (lf 117110136283283) (lf 9150611980239078457396) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 999900281742016524) (lf 1531963) (lf 1531963)) (lf 136904298930389) (lf 3342663)) (node (node (lf 1318945) (lf 8855392028460266979400) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 12349292570) (lf 869299194305052832) (lf 869299194305052832)) (lf 1876195) (lf 1035933476472012864))) (node (node (node (lf 1597587) (lf 1035926877187244060) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 8855446081551400173658) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 118760746287240) (lf 7583957040)) (node (node (lf 1302667) (lf 8412697176895033917484) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 7305676339897124077576) (lf 3557187603) (lf 3557187603)) (lf 14295916691) (lf 140204243140798)) (node (node (lf 5972959255) (lf 981886979388653626) (lf 5972959255) (lf 5972959255)) (node (lf 846779546229620890) (lf 828750302298767380) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610245066907) (lf 109960223064092)) (node (node (lf 1335331) (lf 8486511190180933402696) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7453376406470775062560) (lf 1613893) (lf 1613893)) (lf 1099008066820260004) (lf 1117002667811340360))) (node (node (node (lf 11074117765) (lf 1035937872303685660) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 9150666049822886068324) (lf 130303739076749) (lf 130303739076749)) (lf 44535388872717) (lf 2023651)) (node (node (lf 3288473609) (lf 900818887292551220) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 7969876220142187741192) (lf 103915996881045) (lf 103915996881045)) (lf 1098995421161226388) (lf 3244303)) (node (node (lf 120407194820755) (lf 8265042170506912530496) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732696719620923834398) (lf 101165002522644) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 105784551419033653416149022) (lf 1116987273641295879)) (node (node (lf 29140078338053) (lf 1008918473160179788) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 855785096081817648) (lf 125908377215173) (lf 125908377215173)) (lf 1108016365720617126) (lf 119856096297046))) (node (node (node (lf 9731907717) (lf 1080983764853276700) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 828743704423596040) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 8523800663)) (node (node (lf 10403094675) (lf 9371900851529957670964) (lf 10403094675) (lf 10403094675)) (node (lf 16577257623) (lf 6272559594774731063308) (lf 16577257623) (lf 16577257623)) (lf 66526963769431) (lf 3309863)) (node (node (lf 2214846487) (lf 9150611986836148224064) (lf 2214846487) (lf 2214846487)) (node (lf 35738289045536) (lf 8191075027137100775446) (lf 35738289045536) (lf 35738289045536)) (lf 53332622901280) (lf 1080962874132037643)) (node (node (lf 125905692565637) (lf 8265123246295321624660) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 14899675230) (lf 56630687883331) (lf 56630687883331)) (lf 1941733) (lf 1117012563684425818)))) (node (node (node (node (lf 1106053) (lf 1144050654123114616) (lf 1106053) (lf 1106053)) (node (lf 96768164659336) (lf 1144037459110920278) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 122059347443786) (lf 44535120437257) (lf 44535120437257)) (lf 17114718439)) (node (node (lf 112711552835717) (lf 900814489246040108) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 693629114774667272) (lf 16174686383) (lf 16174686383)) (lf 62127843418129) (lf 16376496316)) (node (node (lf 116560313360530) (lf 7379562422871689527354) (lf 116560313360530) (lf 116560313360530)) (node (lf 34088820293658) (lf 122055186694156) (lf 34088820293658) (lf 34088820293658)) (lf 123159866671304) (lf 3342673)) (node (node (lf 35736342732817) (lf 1008916274136924232) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033730115) (lf 10335420442) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 1116998270033264704))) (node (node (node (lf 1409359877) (lf 981886979388424220) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 9150612001129799385178) (lf 24741897609229) (lf 24741897609229)) (lf 12175202411205714526218) (lf 132507124990128)) (node (node (lf 1433735) (lf 8486511174787770613804) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 909828288926007304) (lf 12148170899) (lf 12148170899)) (lf 1744981) (lf 3195139)) (node (node (lf 5972860937) (lf 8412697184591615311930) (lf 5972860937) (lf 5972860937)) (node (lf 12685107373) (lf 7453205263087864905748) (lf 12685107373) (lf 12685107373)) (lf 122060489244826) (lf 136347495137287)) (node (node (lf 3422871587) (lf 8486529204579442917448) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 118757993938976) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 112159246434380))) (node (node (node (lf 13221798021) (lf 1117004865827602460) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 9372063014101892137072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 43985633050636) (lf 1859763)) (node (node (lf 5436219409) (lf 8855337974269622157364) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 7969885227341442498568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106488855) (lf 3227927)) (node (node (lf 981886983952621706) (lf 9150485886046581620800) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575599) (lf 1071957876316946452) (lf 12953575599) (lf 12953575599)) (lf 140202833862863) (lf 837768495797583924)) (node (node (lf 10773132750418740527108) (lf 9150593979034708475980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 7305766433879904206896) (lf 117111747289221) (lf 117111747289221)) (lf 16040960171) (lf 126450683002891))) (node (node (node (lf 106507) (lf 1117018059967332380) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 81372987424776) (lf 11745452199) (lf 11745452199)) (lf 7449731143) (lf 2040055)) (node (node (lf 12013723795) (lf 1035926877187522612) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 828744804203675660) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 8120901719) (lf 3178801)) (node (node (lf 6375596055) (lf 7822338331533634011208) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 101165136740374) (lf 4362469408) (lf 4362469408)) (lf 15101313240) (lf 1116991672963498036)) (node (node (lf 10847144907794593103878) (lf 9150593983432754987092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 108864402407486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177933) (lf 1117015861950873696)))) (node (node (node (node (lf 1597573) (lf 981879282806915100) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1080990361923141718) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 122060286967896) (lf 119310502125765) (lf 119310502125765)) (lf 17114718383)) (node (node (lf 918828891648401546) (lf 9150503889449974857772) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607917) (lf 7969714090555602108424) (lf 132504104607917) (lf 132504104607917)) (lf 101553901350691461298487312) (lf 69826908110910)) (node (node (lf 5838725143) (lf 900822185827434554) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 7969669061156398088212) (lf 105016045559963) (lf 105016045559963)) (lf 1117015867454554312) (lf 3342703)) (node (node (lf 87046201075363972919820304) (lf 1117002666804428872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 882806692772347936) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 109960223178824))) (node (node (node (lf 2483134469) (lf 1035933474257109020) (lf 2483134469) (lf 2483134469)) (node (lf 24741830492172) (lf 9372026973210245202010) (lf 24741830492172) (lf 24741830492172)) (lf 13893198019) (lf 974931)) (node (node (lf 1695919) (lf 9150666019036560490540) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 12349145096) (lf 12550824099) (lf 12550824099)) (lf 46734747664404) (lf 3178761)) (node (node (lf 1269787) (lf 9150611983537613340730) (lf 1269787) (lf 1269787)) (node (lf 864795044787683500) (lf 828753600833699860) (lf 864795044787683500) (lf 864795044787683500)) (lf 53332690034775) (lf 864785690750451723)) (node (node (lf 15235063971) (lf 9150620998433449492552) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 972878685722574886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 531485236082262054) (lf 116557292945492))) (node (node (node (lf 319495) (lf 1035944469373550620) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 16443277380) (lf 3288719403) (lf 3288719403)) (lf 129756131049668) (lf 2007269)) (node (node (lf 10805715081) (lf 9150503893848021368884) (lf 10805715081) (lf 10805715081)) (node (lf 12819308695) (lf 909801896888844296) (lf 12819308695) (lf 12819308695)) (lf 4353854988144777773078) (lf 3178785)) (node (node (lf 18143888236557) (lf 981890277923536960) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 9932767252) (lf 17114325179) (lf 17114325179)) (lf 1144037465621479630) (lf 954862082686615563)) (node (node (lf 15369281699) (lf 9150666036628746534988) (lf 15369281699) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 12752191550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040681643) (lf 139647037456470))) (node (node (node (lf 1155211) (lf 1144050653250650140) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 7010438362724686807048) (lf 16040583343) (lf 16040583343)) (lf 14966972615) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 8265123228703135580212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 7453178237092054122508) (lf 1515701) (lf 1515701)) (lf 66526426865737) (lf 3309887)) (node (node (lf 12819112095) (lf 8486421118188385828936) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1071957876451164182) (lf 106115691389105) (lf 106115691389105)) (lf 15101264032) (lf 1116994970222805003)) (node (node (lf 1892519) (lf 9150666041026793046100) (lf 1892519) (lf 1892519)) (node (lf 8486430125394151096454) (lf 7969885260326791331908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906480301) (lf 1117018061242564708)))) (node (node (node (node (lf 1204363) (lf 900818886352863260) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1144046255204073558) (lf 11611234467) (lf 11611234467)) (lf 972888033719779464) (lf 62129856716849)) (node (node (lf 1187975) (lf 981879282807259180) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 6272640657369000624136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6107619411) (lf 140204310257855)) (node (node (lf 2214780949) (lf 9150485882748046737466) (lf 2214780949) (lf 2214780949)) (node (lf 102816351084699) (lf 7305604288900155785236) (lf 102816351084699) (lf 102816351084699)) (lf 51683154083866) (lf 98965106622475)) (node (node (lf 123156108132496) (lf 8486484168583169130568) (lf 123156108132496) (lf 123156108132496)) (node (lf 15235342531) (lf 999900283084193824) (lf 15235342531) (lf 15235342531)) (lf 6778552356) (lf 1026930675532202056))) (node (node (node (lf 10000343173) (lf 109956934729756) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059301) (lf 9150666047623862812768) (lf 103915460059301) (lf 103915460059301)) (lf 1679437) (lf 679987)) (node (node (lf 2214731789) (lf 7379562419573154644020) (lf 2214731789) (lf 2214731789)) (node (lf 3557179412) (lf 8191210127429340741640) (lf 3557179412) (lf 3557179412)) (lf 119311307415701) (lf 3195149)) (node (node (lf 50031738707987) (lf 7527172407557188288576) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 828759098391920660) (lf 69823350956091) (lf 69823350956091)) (lf 69825498701911) (lf 981879286095626284)) (node (node (lf 8338730055520019054755) (lf 954875276960628812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 999900283755282474) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720846534) (lf 1117009264881107028))) (node (node (node (lf 1368199) (lf 125351037157404) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 7305541231908302716936) (lf 3154468903) (lf 3154468903)) (lf 129756131000460) (lf 8523817079)) (node (node (lf 1204243) (lf 8265096207105371308084) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 8191327221019652587528) (lf 12819259559) (lf 12819259559)) (lf 48934106603593) (lf 3309861)) (node (node (lf 17594132414476) (lf 8486484164185122619456) (lf 17594132414476) (lf 17594132414476)) (node (lf 17114325151) (lf 828750302432985110) (lf 17114325151) (lf 17114325151)) (lf 1144036915530023070) (lf 981883680853491723)) (node (node (lf 15369347237) (lf 1026937269984608340) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 118759604551760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 130857723052202) (lf 1026940571136852058))) (node (node (node (lf 1155085) (lf 9371756731943835041836) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 7969669054559328321544) (lf 35737416605713) (lf 35737416605713)) (lf 53331750412365) (lf 991320)) (node (node (lf 5704491029) (lf 9150566944242804670516) (lf 5704491029) (lf 5704491029)) (node (lf 2039993) (lf 828759097855049740) (lf 2039993) (lf 2039993)) (lf 6510288969) (lf 3162439)) (node (node (lf 14966579355) (lf 8043735289215570313288) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 118757322850326) (lf 106115557105825) (lf 106115557105825)) (lf 6778806307) (lf 105562176667712)) (node (node (lf 12416589991) (lf 1035947767908483158) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 13153992772) (lf 1646665) (lf 1646665)) (lf 62129856897071) (lf 1117019160754192486))))) (node (node (node (node (node (lf 548883) (lf 1117024658312331376) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 1035951066443415638) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 118760544075846) (lf 44535120453641) (lf 44535120453641)) (lf 16175194287)) (node (node (lf 81000834017446539126980612) (lf 9150449846254446313516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 828747002958528520) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 44535388905489) (lf 2007277)) (node (node (lf 117110136283269) (lf 9150620987438333214772) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 12349177868) (lf 34638576115739) (lf 34638576115739)) (lf 136903762026697) (lf 3195211)) (node (node (lf 35736342749213) (lf 9150539933640156676168) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194036617376) (lf 107762474844186) (lf 869299194036617376) (lf 869299194036617376)) (lf 15369789635) (lf 1035933474257109003))) (node (node (node (lf 1597603) (lf 1116991671687872540) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 9150593986731289870426) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 132507192107185)) (node (node (lf 1433739) (lf 8486484153190006341676) (lf 1433739) (lf 1433739)) (node (lf 1482931) (lf 93467615510536) (lf 1482931) (lf 1482931)) (lf 14698569923) (lf 140203706269886)) (node (node (lf 5972877321) (lf 1008908577555529786) (lf 5972877321) (lf 5972877321)) (node (lf 855786745484361882) (lf 7010483405318030360596) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610245001371) (lf 116553869918219)) (node (node (lf 2617548835) (lf 8855446071655795523656) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 8191246169420499304480) (lf 55530236715075) (lf 55530236715075)) (lf 1099004218327990436) (lf 1117002666804314123))) (node (node (node (lf 13221601413) (lf 1080973869248479260) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 9372063007504822370404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 43985633099844) (lf 2023635)) (node (node (lf 5435957257) (lf 8043681235024925491252) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 107761266884616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1098997070629994644) (lf 3260687)) (node (node (lf 120409073868947) (lf 8412616123096857378880) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719070832476190) (lf 972878684514615316) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123710025195727) (lf 1116987274648551468)) (node (node (lf 55528894341157) (lf 1117004865827684428) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 101166881570864) (lf 117111478853765) (lf 117111478853765)) (lf 9076870067985174806694) (lf 123154362794070))) (node (node (node (lf 13490004101) (lf 1117012562409111580) (lf 13490004101) (lf 13490004101)) (node (lf 11879702699) (lf 666607517010395144) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 7986798679)) (node (node (lf 12013707411) (lf 981883680853770292) (lf 12013707411) (lf 12013707411)) (node (lf 855785096216887446) (lf 828743704692031500) (lf 855785096216887446) (lf 855785096216887446)) (lf 6510288983) (lf 3162411)) (node (node (lf 4228128799) (lf 9150620994035402981440) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 828753600967917590) (lf 4362584112) (lf 4362584112)) (lf 53332622835744) (lf 1116991671687872519)) (node (node (lf 8412526040113556504708) (lf 8855419056655101018196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1071978769453793374) (lf 56630687948871) (lf 56630687948871)) (lf 1941709) (lf 1026943867054456843)))) (node (node (node (node (lf 1138821) (lf 810742494416699420) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 1035953265466703958) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166948361) (lf 14496235600) (lf 48933166948361) (lf 48933166948361)) (lf 16040911055)) (node (node (lf 774698310208405636) (lf 8265042159511796252716) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460909) (lf 828750301493461000) (lf 12953460909) (lf 12953460909)) (lf 62128917192777) (lf 2089087)) (node (node (lf 954862087049461892) (lf 9150449853951027707962) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34088820228122) (lf 828744804740546580) (lf 34088820228122) (lf 34088820228122)) (lf 136354476007636) (lf 3277151)) (node (node (lf 53330676293661) (lf 1026930672914841672) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 828753601639006240) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 1144019867529101376))) (node (node (node (lf 2483101701) (lf 1116994970222805020) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8855473103149164445786) (lf 26941055082509) (lf 26941055082509)) (lf 13893214411) (lf 16175186096)) (node (node (lf 1695879) (lf 9150593961442522431532) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 101164197216264) (lf 1532083) (lf 1532083)) (lf 48933972254741) (lf 3227907)) (node (node (lf 5972959241) (lf 8486484160886587736122) (lf 5972959241) (lf 5972959241)) (node (lf 12953559221) (lf 720657309608706068) (lf 12953559221) (lf 12953559221)) (lf 122060489179290) (lf 136348502523932)) (node (node (lf 11208532131) (lf 8855464086054305038408) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 122056528871456) (lf 55531042054213) (lf 55531042054213)) (lf 56631493189671) (lf 1026932871938015243))) (node (node (node (lf 1105927) (lf 116554004594716) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1103490769484300296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130305886871749) (lf 1728691)) (node (node (lf 9731940489) (lf 9150485879449511854132) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 8191246156226359771144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 65427317907527) (lf 3195163)) (node (node (lf 981886983751221386) (lf 9150503900445091135552) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575583) (lf 8191210134026410508308) (lf 12953575583) (lf 12953575583)) (lf 140202833862815) (lf 864790093561856052)) (node (node (lf 10773348923200854310916) (lf 9150611993433217990732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 104465416306736) (lf 125907840311429) (lf 125907840311429)) (lf 15906463915) (lf 136347495612423))) (node (node (node (lf 221195) (lf 1144039658134208540) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 5682272789415183171592) (lf 12819226795) (lf 12819226795)) (lf 13893198023) (lf 17114783975)) (node (node (lf 14161207443) (lf 1080962874132316212) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287171734) (lf 6051225687487578062860) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 53332287332425) (lf 3211569)) (node (node (lf 6375858207) (lf 918844280918343752) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 972878684648833046) (lf 106115691421881) (lf 106115691421881)) (lf 123709958062240) (lf 102263910219834)) (node (node (lf 11745419427) (lf 9371954912317672259668) (lf 11745419427) (lf 11745419427)) (node (lf 127007083520195) (lf 12751339582) (lf 127007083520195) (lf 127007083520195)) (lf 16175177901) (lf 1117015860944044043)))) (node (node (node (node (lf 1204359) (lf 1008900880973791260) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 1117019159478976598) (lf 32438747504683) (lf 32438747504683)) (lf 110514274869385) (lf 140203773452495)) (node (node (lf 918828891447050372) (lf 954857684774584364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460881) (lf 8191075019440519381000) (lf 12953460881) (lf 12953460881)) (lf 1728595) (lf 69826907979838)) (node (node (lf 10256777031044682629126) (lf 8043681238323460374586) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399583387) (lf 8191029990041315360788) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 3252619)) (node (node (lf 123708011454623) (lf 1144024264971305032) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 891813892027105312) (lf 15235326147) (lf 15235326147)) (lf 6778798148) (lf 109956934729739))) (node (node (node (lf 4630618117) (lf 1116998268757737500) (lf 4630618117) (lf 4630618117)) (node (lf 26391299260428) (lf 9372063002007264231514) (lf 26391299260428) (lf 26391299260428)) (lf 14698537163) (lf 974899)) (node (node (lf 7600842271574581133446) (lf 9372062976718496792620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 7305766411889671651336) (lf 12550824083) (lf 12550824083)) (lf 48384216432660) (lf 3227913)) (node (node (lf 50029859676187) (lf 9150620990736868098106) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 8781397857995132813332) (lf 1564735) (lf 1564735)) (lf 53332690034767) (lf 918828887084204043)) (node (node (lf 11476983971) (lf 9371981927318366765128) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 12349390886) (lf 117111478853827) (lf 117111478853827)) (lf 131407143526599) (lf 1026937269984591883))) (node (node (node (lf 581639) (lf 1117009263874179100) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 16443326538) (lf 3288719399) (lf 3288719399)) (lf 112713499443340) (lf 2007253)) (node (node (lf 11879456905) (lf 9371864822732938641460) (lf 11879456905) (lf 11879456905)) (node (lf 12416508055) (lf 111059801817096) (lf 12416508055) (lf 12416508055)) (lf 4353854987594686316566) (lf 3211553)) (node (node (lf 15944730714125) (lf 1008911876090413120) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 8191327227616722354196) (lf 140200551866543) (lf 140200551866543)) (lf 1008928926708908190) (lf 954862086377865268)) (node (node (lf 125905692565667) (lf 9372062994310682837068) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1071961177267748926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15235375275) (lf 139646433148939))) (node (node (node (lf 1269899) (lf 7822230229749414133804) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (lf 16040714439) (lf 8121139288)) (node (node (lf 1220629) (lf 8412697181293080428596) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (lf 5973385289) (lf 3350935)) (node (node (lf 14966595743) (lf 8855355999663247949896) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 108861718052886) (lf 106115691389089) (lf 106115691389089)) (lf 1859683) (lf 1116994971498381370)) (node (node (lf 11879637157) (lf 9372062998708729348180) (lf 11879637157) (lf 11879637157)) (node (lf 1035937878814244998) (lf 108864805060676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1957999) (lf 1080990361923141643)))) (node (node (node (node (lf 1335435) (lf 918833285130780700) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1144050653250650198) (lf 12550774955) (lf 12550774955)) (lf 110514207752328) (lf 7584202832)) (node (node (lf 1302673) (lf 1116987273641639980) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 828753600028393480) (lf 1466419) (lf 1466419)) (lf 5839151171) (lf 140203773386943)) (node (node (lf 1543675913) (lf 9371846811632964010042) (lf 1543675913) (lf 1543675913)) (node (lf 855787295844221098) (lf 693635711844433940) (lf 855787295844221098) (lf 855787295844221098)) (lf 51683154018330) (lf 9060401163)) (node (node (lf 123158188531870) (lf 9150566955237920948296) (lf 123158188531870) (lf 123158188531870)) (node (lf 14161633475) (lf 12349341728) (lf 14161633475) (lf 14161633475)) (lf 125909316706469) (lf 1035937874518523976))) (node (node (node (lf 11074084997) (lf 981894675969933340) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 9372026976508780085344) (lf 95119232770189) (lf 95119232770189)) (lf 44535388921925) (lf 64877763379250)) (node (node (lf 3288473613) (lf 9150449850652492824628) (lf 3288473613) (lf 3288473613)) (node (lf 29140413874196) (lf 104462731952136) (lf 29140413874196) (lf 29140413874196)) (lf 1098997070630109380) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 7822320312737077985344) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 882806691967041556) (lf 69823350956079) (lf 69823350956079)) (lf 53332690001951) (lf 1008900880973791243)) (node (node (lf 1351717) (lf 8265096220299510841420) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 12349423658) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720846502) (lf 1117009263874179083))) (node (node (node (lf 1630343) (lf 136347495612444) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 76974940848136) (lf 4228243499) (lf 4228243499)) (lf 1695823) (lf 8121147495)) (node (node (lf 1543675923) (lf 8412670159695316156468) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 118756383326216) (lf 12819161239) (lf 12819161239)) (lf 66526426882133) (lf 3162407)) (node (node (lf 15944663597068) (lf 8855419045659984740416) (lf 15944663597068) (lf 15944663597068)) (node (lf 9371810785588751483038) (lf 7305631311597431685142) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1843297) (lf 1008905279020367883)) (node (node (lf 12148056197) (lf 1035944469373567060) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1507408) (lf 1630279) (lf 1630279)) (lf 129757540335786) (lf 1035947767908483083))) (node (node (node (lf 42333143932933) (lf 8043618180232095678508) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446957) (lf 8191029983444245594120) (lf 62126769446957) (lf 62126769446957)) (lf 62127843434569) (lf 136905708437720)) (node (node (lf 5704687637) (lf 9371927873127721943092) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 96766418878476) (lf 12953526453) (lf 12953526453)) (lf 8120967257) (lf 3211591)) (node (node (lf 12819095703) (lf 8265096218100487585864) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 828750302701420570) (lf 106115288670369) (lf 106115288670369)) (lf 6913024067) (lf 981890281211904064)) (node (node (lf 11879637129) (lf 1080983764853276758) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 118760409858116) (lf 44535120453701) (lf 44535120453701)) (lf 13503521126143398363182) (lf 1144040757645852683))))) (node (node (node (node (node (lf 548899) (lf 1144050653250650119) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 1080987063388209238) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964745) (lf 122059079008326) (lf 48933166964745) (lf 48933166964745)) (lf 140203907735783)) (node (node (lf 112709673787525) (lf 7527172396562072010796) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 7010456377123196321800) (lf 11879702701) (lf 11879702701)) (lf 62128917192781) (lf 2007229)) (node (node (lf 98966046916740) (lf 9150666023434607001652) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638576050203) (lf 855760900383555596) (lf 34638576050203) (lf 34638576050203)) (lf 136904298930377) (lf 3178833)) (node (node (lf 4362346525) (lf 9371900862525073948744) (lf 4362346525) (lf 4362346525)) (node (lf 869298094524989600) (lf 108861986488346) (lf 869298094524989600) (lf 869298094524989600)) (lf 15369789603) (lf 1116998269764829248))) (node (node (node (lf 7158066364012550996100) (lf 1144013269854748700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8486529214475047567450) (lf 26941055131685) (lf 26941055131685)) (lf 50033081294923) (lf 16175186156)) (node (node (lf 1695883) (lf 8855419034664868462636) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 7305703361494888349704) (lf 12550840499) (lf 12550840499)) (lf 14698569875) (lf 1148553160883421374)) (node (node (lf 2214764553) (lf 1080966172667199546) (lf 2214764553) (lf 2214764553)) (node (lf 12953559227) (lf 7231844334202947633172) (lf 12953559227) (lf 12953559227)) (lf 120410684874907) (lf 116557561364508)) (node (node (lf 2885984291) (lf 9150593976835685220424) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 108862389141536) (lf 55530505150531) (lf 55530505150531)) (lf 9003074083391570215076) (lf 1117002668079775816))) (node (node (node (lf 11074183301) (lf 1117002666804314140) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 9150666050922397696102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 43985633099788) (lf 2023603)) (node (node (lf 3288604689) (lf 8412616116499787612212) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 7453376393276635529224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 52232775721043) (lf 3293455)) (node (node (lf 837756402512576650) (lf 8486403099391829803072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575611) (lf 999900282278887444) (lf 12953575611) (lf 12953575611)) (lf 140202833862875) (lf 1116987273641295883)) (node (node (lf 55528357404677) (lf 8412697194487219961932) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907571875973) (lf 972878686393663536) (lf 125907571875973) (lf 125907571875973)) (lf 16040960227) (lf 125351037157387))) (node (node (node (lf 13490069641) (lf 1035951066443415580) (lf 13490069641) (lf 13490069641)) (node (lf 12819243183) (lf 7969660047360073564168) (lf 12819243183) (lf 12819243183)) (lf 5302214727) (lf 17114800375)) (node (node (lf 14161191059) (lf 1008905279020646452) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270054) (lf 7453151215494289850380) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 66526426882121) (lf 3195179)) (node (node (lf 2080595991) (lf 9150666030031676768320) (lf 2080595991) (lf 2080595991)) (node (lf 4362584096) (lf 828759098526138390) (lf 4362584096) (lf 4362584096)) (lf 53332220182560) (lf 1116991672695062580)) (node (node (lf 1368103) (lf 9150566961834990714964) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 15973417070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941677) (lf 1035951066443415563)))) (node (node (node (node (lf 1204357) (lf 954857684640038940) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 1117018059967332438) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852041) (lf 14898937936) (lf 48933703852041) (lf 48933703852041)) (lf 16040911023)) (node (node (lf 918813498284261508) (lf 9150485875051465343020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686289) (lf 7305631303900850290696) (lf 11879686289) (lf 11879686289)) (lf 101553310987325458780586000) (lf 69826438225983)) (node (node (lf 116560313360516) (lf 7527172404258653405242) (lf 116560313360516) (lf 116560313360516)) (node (lf 32438948806682) (lf 7305586274501646270484) (lf 32438948806682) (lf 32438948806682)) (lf 136354006204616) (lf 3318163)) (node (node (lf 4362346513) (lf 1035937872303800392) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 8191102054232423186464) (lf 13356277955) (lf 13356277955)) (lf 1859779) (lf 954873077803057163))) (node (node (node (lf 4630585349) (lf 900825483422728220) (lf 4630585349) (lf 4630585349)) (node (lf 26391299309604) (lf 9150621008329054142554) (lf 26391299309604) (lf 26391299309604)) (lf 13758980291) (lf 16175169712)) (node (node (lf 1433759) (lf 9150611975841031946284) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 972878683709308936) (lf 1466531) (lf 1466531)) (lf 48384216547396) (lf 3293443)) (node (node (lf 48380659286036) (lf 9150566947541339553850) (lf 48380659286036) (lf 48380659286036)) (node (lf 12953559213) (lf 7969714097152671875092) (lf 12953559213) (lf 12953559213)) (lf 120410617757850) (lf 136347495137291)) (node (node (lf 11476967587) (lf 9150611991234194735176) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 999900283352629284) (lf 55531042086981) (lf 55531042086981)) (lf 61029808136231) (lf 1035940071326973963))) (node (node (node (lf 73735) (lf 981901273039798300) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 16442884116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 112713566560397) (lf 1108019663920054450)) (node (node (lf 10805715085) (lf 7822338320538517733428) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 108860778528776) (lf 12416606375) (lf 12416606375)) (lf 52232641372183) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 954868679890862144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114341567) (lf 8191246162823429537812) (lf 17114341567) (lf 17114341567)) (lf 140202699612367) (lf 900818886352863243)) (node (node (lf 11611185315) (lf 9150621000632472748108) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 104465953325118) (lf 125908377182341) (lf 125908377182341)) (lf 16040878283) (lf 136348502523990))) (node (node (node (lf 352267) (lf 1117019159478976540) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 6493929528659879837704) (lf 16040452267) (lf 16040452267)) (lf 14966972619) (lf 2089207)) (node (node (lf 12013756563) (lf 1116991671688151092) (lf 12013756563) (lf 12013756563)) (node (lf 1107989973884518550) (lf 6272586616372495335436) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 66526963769429) (lf 3244351)) (node (node (lf 10805829787) (lf 8043699260418551283784) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 999900282413105174) (lf 106115691421873) (lf 106115691421873)) (lf 15101313184) (lf 1035930175722176523)) (node (node (lf 1368227) (lf 9150611997831264501844) (lf 1368227) (lf 1368227)) (node (lf 127007486189767) (lf 122058542137406) (lf 127007486189767) (lf 127007486189767)) (lf 15906676941) (lf 1080989262411497483)))) (node (node (node (node (lf 1335431) (lf 1116987273641295900) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 1144040757645852758) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 119310502109321) (lf 9372026984762097385646)) (node (node (lf 81605370723245044590002182) (lf 9150539918246993887276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817457) (lf 87970057289736) (lf 16174817457) (lf 16174817457)) (lf 5839167571) (lf 69826371108926)) (node (node (lf 10671546515) (lf 8412616119798322495546) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 5903651739295679725588) (lf 105015911276699) (lf 105015911276699)) (lf 52232909840411) (lf 3187075)) (node (node (lf 123708011454609) (lf 8265123239698251857992) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 101165807829024) (lf 13624729795) (lf 13624729795)) (lf 6778798116) (lf 1008916276754251848))) (node (node (node (lf 4630683653) (lf 918844280247222300) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9150612004428334268512) (lf 97318390292645) (lf 97318390292645)) (lf 14698504387) (lf 811091)) (node (node (lf 1187857) (lf 8043618184630142189620) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 7453340364479616499720) (lf 1482805) (lf 1482805)) (lf 119311307530437) (lf 3326217)) (node (node (lf 50031738724379) (lf 9150666026733141884986) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 7453250299084138692628) (lf 35738356244527) (lf 35738356244527)) (lf 69825498701915) (lf 954857684640038923)) (node (node (lf 12013887651) (lf 9150666034429723279432) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 999890383050244134) (lf 125907571876035) (lf 125907571876035)) (lf 135805726941383) (lf 1035944469373550603))) (node (node (node (lf 1122439) (lf 1144030862041055260) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 2007120) (lf 4228259887) (lf 4228259887)) (lf 129756131049612) (lf 2007221)) (node (node (lf 11879587985) (lf 954862082821095476) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 972852292208951304) (lf 16577405095) (lf 16577405095)) (lf 1777753) (lf 3293473)) (node (node (lf 18143888187405) (lf 1116998268757917760) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 118757188632596) (lf 140200551866527) (lf 140200551866527)) (lf 1144037465621479582) (lf 98965106901044)) (node (node (lf 12148121765) (lf 981901273039814740) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 13154844740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857723248842) (lf 139647305891926))) (node (node (node (lf 1400971) (lf 8043591158634331406380) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 7453160220494521352200) (lf 35737416622125) (lf 35737416622125)) (lf 16040845519) (lf 991350)) (node (node (lf 29139004465171) (lf 8486484157588052852788) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581241) (lf 828750301761896460) (lf 1581241) (lf 1581241)) (lf 8120901717) (lf 3178821)) (node (node (lf 10671579287) (lf 9150503904843137646664) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 10066984982) (lf 106115691323553) (lf 106115691323553)) (lf 6913040483) (lf 900825487650652224)) (node (node (lf 12416508069) (lf 1008926169741606998) (lf 12416508069) (lf 12416508069)) (node (lf 1035941177416278150) (lf 111063828348996) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826572574823) (lf 1117019160485757030)))) (node (node (node (node (lf 1597579) (lf 981883680853491740) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 8412724223781565628506) (lf 11745452195) (lf 11745452195)) (lf 972888033719779464) (lf 7584202800)) (node (node (lf 1433745) (lf 1144008871808516140) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 7305658325498614562824) (lf 3959857203) (lf 3959857203)) (lf 14698586323) (lf 140204243271902)) (node (node (lf 5972877333) (lf 9150503897146556252218) (lf 5972877333) (lf 5972877333)) (node (lf 855787295844221082) (lf 6125039689778361270292) (lf 855787295844221082) (lf 855787295844221082)) (lf 50033282596890) (lf 94567328481308)) (node (node (lf 1008911880453079184) (lf 9371927884122838220872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 8191210140623480274976) (lf 15235375299) (lf 15235375299)) (lf 130307497435301) (lf 1035937874786959432))) (node (node (node (lf 13221568645) (lf 1008916274136809500) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 9372063005305799114848) (lf 103915460059277) (lf 103915460059277)) (lf 44535388921869) (lf 2007267)) (node (node (lf 5435957261) (lf 7527172400960118521908) (lf 5435957261) (lf 5435957261)) (node (lf 3557064724) (lf 7305793433487435923464) (lf 3557064724) (lf 3557064724)) (lf 1098997070630109332) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 900825484362317888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 891813891221798932) (lf 69823350956063) (lf 69823350956063)) (lf 52232909938767) (lf 1026915279751708683)) (node (node (lf 55528357404707) (lf 8855392030659290234956) (lf 55528357404707) (lf 55528357404707)) (node (lf 117111747322053) (lf 104465013653546) (lf 117111747322053) (lf 117111747322053)) (lf 1071983720075411622) (lf 1117009265149542484))) (node (node (node (lf 1122313) (lf 1008926169741606940) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 5682263782215928414216) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 8121147479)) (node (node (lf 1812111379) (lf 8486457135990288580660) (lf 1812111379) (lf 1812111379)) (node (lf 16577454247) (lf 122054918258696) (lf 16577454247) (lf 16577454247)) (lf 5973401685) (lf 3211559)) (node (node (lf 17594132365324) (lf 9150566950839874437184) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 720658409120333846) (lf 1581121) (lf 1581121)) (lf 53332690018385) (lf 1026919677798285323)) (node (node (lf 15369412773) (lf 1117009263874195540) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 999917876880851032) (lf 47834058006599) (lf 47834058006599)) (lf 130857051963562) (lf 1080983766665396314))) (node (node (node (lf 42334217805837) (lf 9150422824656682041388) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 82472499068936) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192783) (lf 136905708437688)) (node (node (lf 29139004465157) (lf 9150593965840568942644) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 101164465651724) (lf 16711622837) (lf 16711622837)) (lf 8120901705) (lf 3227975)) (node (node (lf 14966579351) (lf 8412670170690432434248) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 96767358402586) (lf 869299194305118384) (lf 869299194305118384)) (lf 6913024035) (lf 1026926277217255488)) (node (node (lf 12416508041) (lf 1117012562409111638) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 122058944790596) (lf 48933166964805) (lf 48933166964805)) (lf 16175194343) (lf 1117024657037197319))))))
set_option maxRecDepth 524288 in
private def p24983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9e037825d060e1b9a682c39307a5340e1bd868a9a030a941624cff80b205f405a4cfd8bca177267dc6110d3d33e62c185a099ef178467ac6010bb533ce14686b0999f01646674cf1815e0662677c5770b3133b62f5868a99d70c1c0b4813c99d30ab41914c37830230da673c6170b1217721f3c38907cd339630180b499b311dc66c4ce388e60fe261bc273186d338623983f699bf160c2ee4cdd8b12170266dc5e10bb9336634e8cbc99af0a7c1844ccb8ca21a2a383c70d0e0d32f6139861684870e3c1fc4241848609020d8c1b103c9311635a806084931794317424584921a241224c19877e114a4aac5e50d151c6601081188e2f008407582c703c9089e2f3824a842f01bc11381a7042d0e4e1ca83930c9d0bb6070811885cb0b9432382ec842f094c10b471580d6332a35cc06b0d711b1e02986c68d530154354421984ba0862377c0530ddd0a1612b82848e27255460c41a984b606a2388c40f18891a0e328868280c3013c030413d80da04f20f4c05303d102160358084827f01b409f414180da05021f4c05507d102060358080885701c421543e780aa0f9a1f5c05507d5020e03580828e1f121c22246ad8e2a1ab2386c71719791bd637a87128e171bd438546f98dea1be236dc70f0db51b66388870c8d571c6435546af8e321b62004c6af00111ab635680088d571aac0044341860e05a412e83409987014c6614c5980ee3162628c07718a110e603c8438812b01cc04a409180e602422d1c6530b450b2632b82c88597195c165422380ee088a0dac077036912fe32a84be87e701741f9406980ae01a2047c073011d0236039808c812701cc049411980b204622d0c6530b4116a632985a88b4b194c2d245a78ca6169a262c6550989130632a84c0897b195425e44c38caa130a163c657058d0b3632b82cc858b195c16246818ca21a02612c0751849052603a8148828f01d40a3414d80ea05321fac05d07e90fde02e83f6988319a433e4c3d8cae3102618c39718790a0601f8c30842f0a0410b4cd58bde1a2a669c58f004d0906120868a843301bc0b48307043204f265bc5f308a5323e0ba856903350fe602e83f88d9f05d42ad42198d9e0862374cc470ab11b3e37486ce8de71c3c37946e184be014c0b48cb70dc2323a377c25f02d20c1c64783450dc31b8438a86ee991301ac05e822d00660202371c00919121b8a668c02307b1333e0b880b48dcf1b9c10c4ccd88e61712665c22d0d8b02f464641eb80a607aa04bc6c5012d1ae635c808499930a2405a4cc7851602d2662c6fb0d65330e12d8c8e8e0b1c643824cc181ae066a383c70709211b263648096997f1a3c1a246bf812e1afc38b86b300c11bc604b86c50e221bc41a24cbd8d7e025a65dc30706891b1e36381ea99730cd41774cb7860e0d02142c361050932d638886f09927002404b8c930d5532ce0be82e699630384657c05902fe0462381c6f50e051b46379870f0da11ae635c80968d831b0404b4cad84d2189a655c49b0a66146a654c179194f099c1ae4ca586760d92374c7110dd1328e38586f50d79322638786ae989b32240c946e5853e0aea140c6e5189a0a02187c29f061d328617b837e993f07d417341fb83f60bba64ec6630a761a520fbc1f705dd326e0678c86990b321445446b1819a1ac264cc2170dcf025c64986e68d971c5437046b58e2a1ad208ac051012e1b2c08a4c8b853e0ae2380c03b18851aee38c86ba8507322c14141a980de014c0d48c9b042e1b7c38c86e68d731afc38b86b88dbb02f411682828d6301cc01c808c8d531b7437186a90d621acc3808c988d871b0c04b4c999932018237fc7150dfd326e0d481ea8ddb1aec38c86ec8d971b2c38a86c29933000c1f44c8780e6321a64bc7110d9d325638b86dc8d9b1c6436646fb8e2e1bea649c7190d8132461bb835c9913025c64486d2829701d40a546c78dc6025c35886c6991f06a40f44c8d8502322e04b86eb19131c5c35f4c8780820232642c5411139320e3308692829f01d40a74c8188e6156a63fc65b0ced31f614b862e98f7181c3504c798caa0efc25e4c778cce0be263ac1890ac531ce09b815898d3195c6344c7184ea0d92637c497096119fe33582f98ca20be433f4c6d89ae158a635c66507c21342634c2a5058d31763358c5c98cf198434a4c658ca219fa631c19106cd318624d851a98bf06341b34c5d8ca20c043404c5b8cce1a8233ec6510cf931661368222831f09fc0c7836a98af1794218845298ab125c2574c53801e008c1e94c51835e08ec1114c2b872e30aa627c0e1020d313638b86ea98970cac1914c49865e1a2a623c0a10162066a622c403159d0fc602e83f09887015c069806898830ca415382c4987f029c0568026836306c40d9864e987b017423683f0987722cc19589369873189c3178269186f11dc05a4b5581ce12a25a7cb55162a132c5a74c3582ea1552619c5370ac930c60698057082e01a20d0c0e1021106760d0809d03391a0e2838682985f035c14d4c2d84d2185a615c07908da10e22abc65703be16a22a9c5570162154a0dac1b5044530a632f8c2789d619e2612c0f10291308e25084a3004d308631a82b8983f09f43114c1d8a66306e24d851892ab255427184e71285255649f84f912a930664ab896109c2252a60bc27d045d3056241848d1395) (q (ReplayFast.packedGroup 6 0x390c71f4e4780ae2b72722c1c5057d390e2028c0c9c83200413e87869c7f01741f54e3d845a0a0a71dc0190016195432983d69c7312ec70d4e0f8cde383a719c4051c651bfe31a82ba87d7300c2078c04800b16bc13086c30dfe0fac00281149c6f015c56c4e358b02168a719c407181938c62008bfa8b87017460145bf8b86190c2df4e2f8152026c0cf4e2d8c7618d42684e2b8862175a714ce150a2138463368e109c4f07142cd4e258152026c0cf8ade87d3015c5594001800e00041f44a7f80b2015c53f4a9780ae2a5a711c5e90b4138762bb859495bf016402b8e1c95b7198c34a4a7d880a2b7a3cbc7970f8a13ec3c9479789ca13a43cb44cb80ba016402b8adb14fa132c5664e218cc217dc3484123955e048c5384e1d9c323874531805900ae387e08d8a709c3b016470c80571519386e00a800b0211386670c8121024e2c3270ccb23023a2d6a532ca790236299270bc12117352a56054809b033529a602c805714fa2a5408d8a689c2b0bec3b04e138242049c5884e1180ba016c30385c29c1f016c02c8353055a0bba706c05d00b2015c5b48aa902422e52705c05b00b20a941754e098b021702703c6650ff1381602d8059069e0b92701c2550d8d1aa635481ea9c030ab46ffc32b063d37f60bb8118807300e406680689bf711d41f94df98b12177a6fbc44f1beb0e4421c4df381be055409f4cbf8cde1a82291c523029d050628b81408deb05b41318cbe873f0e7c32745fd8dea17f26f8c3cf008e169a509c1970add249e32e865f0cb2284c49389fd0a8e37ca493c65d0cbe284c31a86331be20cd41a989271bea14c434e85890612146410984250bbd37d632c8df38c161a7a6f8c65f0cb2197446e8a129b0305441b548dd8c161a82428c3271b01208641080f901fa2142410c82101f623726f7c07f02bd37b6333867c9bd70c9c3454de98c0e379e336869e9bcb197433a4de38cde0d3c3514de18b2e377e31886769b1b05cc6c64d618b06337c6b085d69bbb10c422c4ddb8b0216826b9cd7305750ede1db83c7004d33460078cd09bb3011404a4dd78a6215926eacbbd160a08a45e44dd381f636da63dc66d18f53746241861c9b9f199c6324dcd871a324a6e5c4870ac137262f2845699eb178467a4dc7875e16526e2c1c51915370e2ee85df0bc2185a6e0c5f50d2536fe5918b1902a62b926dec5eb1b7136ee28084bc9b630cbc0398077052636c2576c1c515d910a62138429192536e603c807308ad36ce03c80750a8e14b23aac4ef1aa11c9e03c80751b651c8639080fb01f21d52390c72101fa1c9a6dbc49709be12c26dac0fd096136ce24f852e9b6317b41254cf580f201dc67a4d698cae35a26d7c29f061536b629b851a8f6f0cbc3db4dab893212c26d4c6010c55369e318863709a136960db81b90c9d368e06b817301691136226868a9b43035c0ba80b49b3f2d0c2058b3c9b3b11d41fb4d9b84ca08dc6ccc1af04452f2e1be8375179500f601e80689b2f17dc4db4d958932146a6c9cd8d016a01d41914d9184fa0d926c7c5df0bca10e259ac25504b22cd26c6c07704da02d26c5c5e50bb13626077814e9b0f012c01347dd88da1f726c2c2f50d01360e03f844a9b030d1c156831c9aff11dc6164d7d892e136425847f98aee18f23f3c5770b2d1ede14683868f5f075c16247618cd63192087c0e3028d042e087800f02151ca6394806d00d6056c0c187af0ec215cc3f347af80d61ca4036815b02ba1ebc0c487e68f5f1ca43d787f90a0603ec3db4d7b8cd619f26bcc6490b4135de24f8c789aeb127c25e4d6184de31426acc5e10d151f761cb83f287b717a431743d187a2004c1ed47af9ac21ebc3db8d5909ae1f7425f47fd8a6e158a3e5c49f097d1ebe3d787fd0cb61f2c33c4d738c7216526b8c2a7064535be24f84c29adb01ac0378d429ad70a5c3144d498cb635223e5c4dd0f9535a6196868a9acf0a941644d658792169a6b0c0f51ac1358e10e8c4a9ac301b4035815d0e51357e26b856a9abb13742584d5b8b06175a6acc7af1aaa1ff26abc6890c4d1f760368071092a127c3ee4d558cb619e26a9c26d06b9354625886330cf1353e0c885669a9b127c29447dd8a3e1f726a5c66f0d45352626b86789a8f060c2b74d4384fa08c23d7c7610fce1ebc3ee85471a853516080815c9a8701b403587290ade060c0ad4d41886214a269ac501078612f23d7c06d00e2147c24d87ca8f0b0cd41b3476f843a17623b0c7611a6a1e123b0c7af00da01bc6a0876f1a861a2c19687609a8701b403786570ec30c3c3b04d418f5e0c9c34586550ca21edc3fc87cb09de34fe32f86748feb087418e47af8f5e17843fa47af9a7a17943d74d3d80e201ac69b4d3b8cb219e269cc28d06fd34de24384469a6b01b403587291a6706340ad4d318932147a697c073019e02d2696c68908a534ae1c7841307e13316022808e8dfb1aec37e43e987d233140304d298b12175a693c039011d34960bb80e9028d348e2f984589a43148c6124d1f81c634760b781469a3702fc01a84430109337e2f18cde9a33051c0a580f10a51345e32a868a99bb05f408c4cd399ba185a2dbc59119a516d601180e501ce0fe42da85b70c9d34563318d1389361342688c6250535343e06b81989a1b0fe420e4d0b8cde1a7a684c6010c4d341e1cd83990c9d) (ReplayFast.packedGroup 6 0x399603d8d329cc70a4c3174e6180da01ac6a24e5f8a82146272ec18d1b1d396e33185410d2939660c485669c9f01e401383911c9d395e17b82e499970cbc6654e5581c6041a729c1990add347e68f856c9ca300143d14777800a1dda727c107098539361e5845a9c9705e41ae4e49853e381a723c0f50dc9390e07a82ba9c7f060c1b34e3b84ea0daa71cc4d9141d38de31d82b89c6707cc2df4dfd826e0c3a6e4c1010dc92b9e0dc8ae6953f17d454f4d5b853a356a6d1c3c11bb5367e174817782ee03a40a44d8f8a66158a6b6c4ef0cf5358637f86769abb0f044104d5b826637fa69ec18d02bd34ae195868a9a4f367c5314d218a6e14ec4eb4d11831a158a383c0cb0e0d32ee24b8d5c992f138c69f4c8f8cca18f25e5c33b12652dde32f88f096eb0cec64e475582021d52573c1af0b452b8e26e8d3e95ab04042584ad1879a2b360f185a6959721c408089f2956b17dc6414aa982de02d2553c1bd057d2a9608082ba9547040415f482183b616a23f7c1db0b451c8e00287228fcb06340ac47c78cce1a8a3dac18d12cd13b627684ef09b2264a3d6c2910c5d1e6625887958c760aea3c7c18d0acd1b9e0b486e68e2f038438b47818cc2390a3afc25d197516d623a85b48b87179c2e147538066392a3a7c6891ac11d061338da2850b031c142437d82f60df206ec03101b91cfe0b881188e7b03a46fe47398bc6356a078c17b01e10c46136831084d705ec69041b584d606d228ec5e10a3a178c3f7874f0bce1d040e2806b00de08cc3a040018b5e000239bc06d00de0c3a39ac4770e4b09bc05a45cd88e634aa28ec74f0e6a1e3c28e85e300d601c42248d3d0e7a111c24185cd0bce10ec08587370ae6065c049879510420ebc07c87248e6f1e643af87b50e6e1ef4399c1c51bc11736038806b0e6a11241d18d3d0e7a179c036806f0ea615cc26284bd02ea326c24f8c2515e61734577451d8bce1ccc298873500da01c40358d6d0e7e34f4224851d0e7a0e8c1d787390e6e1d4c6ba47338bce178c035806f0e661d743c04799875e1e623c7c74f0e6a1e3c69e873c8f1f1d3c3c7856a8f2b01c4035806f15c61734573478f8ea61e3c3ca85e30f331d443e3473f8bce178c39f47958e6a01c403583af08911e3e035806f0bce178c39b875d0f691d4e26b873500e201ac28085030ea61e9469f87948e7b01ac03785e70bc61cf43ae87e48ec714042b5475f8a0e140c3cc83af0f1d1cd62f187350bca1eb239ac75f0bce1cd23afc06f00d61d760e282328e6b179439a4759855a0b9a3a8c0fd1b6d1d3e552807100d61d443a785e10ec61d4e24184468ea32a94038806b088e178c3af87590bc21d8c038806b0bca1d44243875d08920e8c1d78aa30ea51d6e33186908eb31d6c03680710a3e126c3ac4aa58bca1d42551c5011ae92a861a78cbe953f0cd465f4a978c96170254ac5830bc6168a53fcd8f0bb1297632682ea8d530a9c194831e800300043544a5b8cca197c3318a48822b101408a47118ce216042dd43eb87d62b643888adc87d738cc1f549d1936a0eac4e8452393e20ebc4e740f181e2148a0f4c1a504be07a2526c0cd1a4d1eae01d81a08f2f127c295471d82f6043a37ac64f0726163401346db9a160d7236cc5e50b1e10bc2eb45c3843a091a2a1c0450119114626f84e509d627aa1f4cc490331005e32e8676800b001453f8017000a01642028b76800b005c1f48401080a00145fd43e9800a391a100c499095d001600285c3023a38da002c5c30236001400b83e907f6005c2028e3b00ae080452e416b8dbe07a2002c017080a38fc002816b152e15a4228840500ae2b5453e843f099e1eaa228c07b1b910fa62028a96800b001400b816b880a2a5454b4005802e0fa471f80bf00d6118420283fb1c7602b402d8057009a00642ae8a97154215a453e816b099e00145708451087214542e98543154a1b6412d809688a302a404d8e3908990df6292814886230c4462840918db6073200bc5c30122005a100c0a90136002c0cc808d011e1144624414184fa0daa08acbf50816300a089c2010b45024602e8059023a2dd200bc05d00ae170c554801701222a3c02b805d00b2046c53a40dd82ae02ec041409180ba015c0488acb00b229d406e805b00ba015c54f805914ea02a404d8c8f03322b341be816b154e2b2412a80cb08c61c7408a409180ae017402c811f14e9005e02b805d1592005c3888aca802f015c02e8ac90f2e170c02c8a7501ba2aa452683fb0032002c08d8113151e15a45668e490d16005c2f985f107aa391a00bc46300b6017402b8a9f0156026c048801704aa097c1308aa717963444568401794b6016c02e8057153e02ac0268017012e1b0c64b8cb50d96330c5518223060617342e58ac715a2050437a8a8906322ad252dc05d00ae01bc0388aa30b9a2b1a048c0ab0136017402b800b017e032c52d8aa7012217ac1be829a9c9302a404d8e3986f20662714c64909851e5e02b805d07f61e5c7148aca8b87170c71c8e4780ba015c5678057158a0ff471b45c39c92102c72385c29c9708b40424e499c8e38e402e8bf49c8f10142008bfb1c7338fc71c8b531c8e015c2028a6a9c8f01745a88e391c7d390e2fb85b087d32f74721840507d1390e02e8bd89c7f017402b8e430e22391c71f8ac89c8f101c56c4e439c8e))) (q (q (ReplayFast.packedGroup 6 0x8ac5de4e199c322a3470f8a629fd30f8450e4fe78792116a7f2c3bd0942130a7f1c5ff0bb13b6e0da8eda9fc301d403b8322962701e45894fdf8ab214b2132c26504d217627eec26504453f6e02585a096c30a9c163414f82f2053a589c391004d2a4e059822294cf29ec5978a6702422c4a53dca9314f6049c5b04a93823604745494fa5873a10e20d6c4c30c8a19342518c23035a33761758cdd05cd3e6677789ff0a762892675c09d1f311d7e52d8fa48da3037c67586d10ebd3f6619d83669faf0cec48f4fd58ce23f4e7d5864e9fa324c429d89289c8313f47204fcf92a20cec4904fcd85d63f2e076864e980f027c04e835c94fb301c53e8c0e85571774302822285530aa415580269f570abc7d54fb780b602ac7db4fab8562009a690c633095d278e69089e2929f253c7d54fc98c9a0b9a7e3cbc706c22e627e2c33b0611278e4ec854113c50f4e02483d3021a0a941c94fc382fe0b92072c0e501ce193a7e0c2b105cd3efe0b9835c9f7b160c3f7c5e70fdd3eee19d8ab49f73120c3114fb780b202a41ae82e49f6b197450b4fb38ca63ec62f38c489f573eac4a8494f89ee253a7d7c4730841253e275894e9f4f3e9c27a84df13253eb64f984df14313eae26f8956912b13dc27588949f5324f4273894e93af275c27984dd1311275e4eb84e712f53e9e4ef84e9130936163338d849f4b198450a4fa3871e0fd27d0c20f007a0822269c66309a53a2e32d8e8a9f3f162c1624f97875e3e5a7cec8b3038a241a7cdc5310ad53e66050855a9f2f0eb44bb4ec7875e0eb44b74cb989323b1a501c4eb140530662f58c1889a7126c2a084d30d2a044465c4f958772130a758c2f71d61138e27184ef13ad3e4e0e28f79857e0ae407a86391ef2130a2c5c1d103ba009a1f6c67103e6162c1f685c09f2317ac22d4f8f8196186c12c82829f1b0d4c63d4f8b8c0e189a6a7c4871a9d3e261d783ad12e93e1e19a8e5a9f0b14146f64f7589b239ca632c5331ee90bd633582f518c93e0e2728f81890e159a7bfc4f101fa1e627bec3351b213dee07e82be9ef30e8c2cc4f77884a11527bac4e50ac53dce29b853b13f938de71b851a9edf3dbc2b14f71804a12a27b7c5310f0a1f1a7b6c2ff1b9d3dae317820308393da668383f89e7f3cfc2974f678bea14c474b4f6384fa3d8a7b2c66d0d413d8e7ac83650bea0cd462d4f618bea3d627afc42508a53d7609983350d513d6e21283a308a53d6613e86209eaf14c419a87c68a17142c6f64f55876e16827a9c27d0c3d3d4629887c69e9f03f415d4f4d814215627a5c4f71aa13d262988e769e8f14c435149c389ba270a7a2c5e90b513d0e27189ba9d4f14c47974dad893236b2701c1e10b5125f62d78e0289db0acc18e44db89b613b427e845113bd136e4be8ea709b525f64ec89eb09ce25f226dc9a709b628227a0c11905c93cfe23785589e7b3cf447e853311e13cf629d853711c93cee27e84eb11cd23b661488ec9e73139444e4f3780ea01dc1904e4189d613fc4c542b385660ad401347459c821d1279ac3350d453cce18e8f318ba2193a797c3490d453cb627085629e5714ec27085608eb714ec3ad4f2989c63552793c67103e616042de4f2589ae131278ec4950c763c72791c5410eb53c862e085bd08ea0fc26d1c5ef1b453c7e2a086909e3b390c2614e5f8936397a78dc5ef0792376a759c27d1d653c660998f17855a0d4c18f4f15855a0d4c18e4f13866a3272788c27d1dcd3c3e26c8f0d8a761582785c48700fe111a784c4d91cdd3c1e2c085a49e0b14ec63a4f03845a0afa75dc6610bee3aea780c3a31dff131477ec4d70cf53bee1e48ef98bde168277bc5ed1a553bd628884bc9de717ac1e485a08b1b16343274ef1808203440464eef8a8214dc5044eed8b0e168275ecebd01c60c8a775c65b0cbe2802774c6b108b53b9e0c6836a9dcb192c18e4ee388b61ac420e4e538162394a770c49f097a1f2c1c8804907a93b7e2c381d30b451bfe37f86789dbb161c0ea85a29db730c42df4ed981f2056276bc07f1a653b5661488e8803300640098e4e9ca702847294ed389ae12f237ac6710de93b4624f804b1d9f011c2614ecd8bd2189a765c651055a19ac3274ec9855a0c92763c49b13bd3b1624c849713fd3b0e0c185709d0b07cc7424d5181fa3542760c3af09653afe067808c9d7b0ab41918e6d02913aee29d86909d7319143514eb789ae37b275ac2990c5d3ace1b58eb3046931c619a8c709d67055c15f4eb1852e0dfa757c4e311ad32b6656862e9d5b0ab4755c67105d53aa60de85a29d4f1374279898a9d4b19c473f45278a4e193a751c29704913a860e28aa29d3f116c03d815e9d3b04cc1924e9b82660cd41924cc78532331a74cc4dd11cd3a5e333869e9d2b199c33ec5070cf93a4e26b84189d23010c04a4e8f8bea09d43164e8d89ae31ba1cfc39d073d3a2e6e086269d1311c405a4e87864e0ab41a3831e9d0b19c43ac4e8380fe08ca740c07f0891293652682bc9cff07cc2e04e7d831a0cac625831d02660cd4699836900f609d41254e7b820239d2526c63b0965093e1088a4d049d39e625381450a5532861a38ca09cef0d4c6a54e758f2a12ca71cce39146d39ce24b8e71875e12ba737c53b0ac533a60a48ce89cdb0ab4735c351063939a6625831d02f20522733c2730c55) (ReplayFast.packedGroup 6 0x1b5435d8083030615bc2b985cd005204f405d835f0aba064c36a86bb0102036c23c82f7168504f60b0816314be1cf45878b1081b7089421d804f030615bc2b985cd017601ac1af855d03261b5436986cd0e1a0944577873d195e297c743802101b604f4111813f042a16bc28a8b3496a32d4c2028b50967302ec0668a6a966f060c2b984d7107634fc4234b3588de37d21cac39507a92cce6d28c58963b0f5401181069637140c62e4b0f880a2c3a58cc8cd0dca246a577ce13080a0484587497d830615cc25d815702a602ec06682f712f92bae0a381a3801e068a52fcb1b163a101452f497d92fa1cf458c4ae582f6051a4bec1831c31219e0258027077a38ba066c1830caa219c04e80d5019a046417b82b100420e1c1c2832d065e0b8416e8fcd0d8e082237ac06f00da2bba363c59d1c5d033617b80cc8b5f2ce421f8b368347008c1ea40cd8306219c2b980cd0976068c5728aea834700fc43380cd01aa060c2b785730a0212dc25d8f47070e1a241c2809900ae195480c839103463eac07986f50c5e33620d1c867019a03540c18573096e12ec01f856f0b9a14047a3901900d60e1c193832f065a1a241c280571c9e31640da81a30b5e2d9c5ac8b6916e62dac5b2816108c225f22d7c06b02c6046c59d8b43167e2d2c5998b3508c216bc3634e4f8bb2192c2c880f31c9d40660c183850ade14bc1a78cea9e8f060c1c38327065e1a2404e809f0296051c29280210046115c1118cdf07a92b9608d8ae490cf060c4334f3582a600cc0414867807e01a420b85729067219c0c88832989f00ec627439788da0e5c1fc47798bc61de2789c6890c5d391e2a3852a9123224c7238d3f1121391e4488e1509d6224a248c45f092138be02581e49c1f0ca41654d4988de10e20cdc0d3033532460f9867118db16242de4c45984612f25f2c21319ad2e8630185d896f30d341c24b4f865a2d3a5b7c4370a512d8e1788c68969f0bc46804b158196118c6464ab180962c4a53dc5af17b1299e0b98c908d7f013c35f47f781be058409f41b9844606e42eb47798b0617623b8cc710c551d3624385648e9718042ec404d809a38543e784cb0e9a0d3c3a5474d809a38543bd87c503221f3c3c2874ba03214f600b87c8899b016c02b820c833f0cd47a3404d815201342988e150f8a132c266809b033e14f438d8c970f0d1c6e0c88c6c8a7b016402b84e514f6383c29e8c970ecd14f66148b78899b132c17b8e04809b132c6f187c509961dc4533809b0152067c02684cd0eee14f428287510ef114f66148786899b1f1463184cb0fee3cd2026c4e500ba01643a68e0f03221d2c0268b5d099a0d9c19a87c70cea1d9a026c1910e3614e429e800500ba015c02680150016133c547811d16520d9c1b5810d09760cdc0618ba10d8600bc6224a679bc61f1427280a90136016402b80150016067c0838a6694d303d46b747eb866e0d923b8ce1509961fac4008de31c1e3c4c72387708fd71f142728e151a7e1d9a265c7eb0996200664b87c48fa7162437144cb89961fac6a487d28fd740b45f28801015a02a42ac87f70f8a016470a87eb1e2629a455882f716dd2ac602b811d05ee2ac2534ca6900b601645a783751c5e0bba534c05914d22d8c598812116292d8e08e812716c53c4e3e280a9013601640cf878714d20644598811d16c538be1568b798dca1dc25a7c80900b6016478982e489971fdc3e2805900ae20042658b4f16f213948014b798d021f3a5a7c05900ae13f480144cb9c5e132c6aa902709971f1426584e52059132e7178801015a02a42ac902d0f8a017402c853b09962de408e8b4e9c5f20043e987c50152026c02c805709ca299c0cf83011a7e2022400c0150016041a3fbce150fee409c3fb87cf09ca1f123fbc66f0fee200469d902b015a02a42ac90290f8a01747178191174938be4008e2e8fef200469d902b015a02a42ac90290f8a026c02d87f7033e06445c747f79a7640ac70a87f7101140b670a87cea05734ec3e2866b0cde1faa814ce150f0d385e5b78e171561409e27e87c4a04b07143f35023826e32aa400c7c5100213f469d4be59c2a1d9a3fbc6590d2216bc33887f69003385417b87c5015a02ac0549023100219bc2ac88090fd619c43fb86170bee2f92811c05b00ae0a5c10750218786388a3f5c8090a761f3a3e2c7eb0f89407e33882f31c154076325901b8c860baa3f5ce150fd613ac32f8e150cf21faa80cc05d00b6016433885c10c960bba3fac32b0fe91dbe3388e0a8dc7179c3b741e9834a1b8c0f44fe38bc23f8a568c5f315a135962f78d648b870cac2e14753817a1d4a6eec5e51bb93b762f88edc96c30ca45b0501781c21cfa214c07108513c0e781836aa02b01246298108a027076c71a47af86621eba808c5e91f15403e198868aa01b09f41b4500b853e402607c82baa00f12646d0c0fb096109a61348da0a00b151c2b75003968a2abc08e8b6ca00301cc03c84589fff10c429741f783ee0ba2701c5e9079a380a7fec5e918f93fee33881f31e413fe62c283bd0b4129be093811b14dd3fde325864305d13fd60f781ba9fe7028c2ac456d8ab615b23afc65b0ebd3fc624c84b29fdf194c3454fed83020d722e0c6710b813f4e6118fd29fd701240864fb594b63ed2786c4811e193ea67d484dd09e624fa70fcbb1160a)) (q (ReplayFast.packedGroup 6 0x3e446f5059819e024a690cd210cf1415e3008aa09b1b034c6c650558cda1a8a5bec07116f939a6195821d056a39a2665c5e71995414e17f87aea0a30cbc827c5ed1a2d41360718148a097038c0b78148811f033c020808e9bef341c1fa424d8bba09342388df6a0933e6451f4e2b8bca38aa823c025044609bc36c50458bce0874195824c9f9b17fc3e94ce58bda398a302c60519c90b2e19882a905952d8e1e584c295030cb45a7804716c527de3e0865f13ed27ee10983088f87061c1b347c18cbe3bac54087c111ca196432e89fb0d3e15340f982f3054a0bac32b81190b123f323e0ceeb1502197c32e89fb1e4e27e40f986590d421a7c2a687c30f82152c1ac80b5208a262403387331bc2226c0de828f0415411627f867a9503197c32d8a811401410e5e98bbd060e2e0a820c33103ae113281fc5f3048a174c22b4c9f865a0a945a782f1193e0dfa744c54d06b61a8a540c65f0cba182c4fd48d98046004c083484f9502213c07c88d8950303ec07e881e94e322cc4568487112511462288a7109ee2a02138c07900b609c4744503d90e203e448350038d120dfa538c4511412114427889de943714cc50d4a3394463dcc5194a63864e0e02095c16f033504968018125161a04ac5384125824a047c531503b8c8a1934174429385260dfa1cac5e10e720e542eb480f81ba203a807c657201d0ede1df84c48443178c11083b719f140e626e8e72a06f179c10e85dca06b10c467e50338c96190c17350318be6116a817c61708e21772816c42d205717946944e0f854e383a813c40500c10e661cc84c29e63178431746998d323cc280cc3fd07cd404e06286be9f97148453f4dbf8b720fe623a83f8999f035c66747078c361c1a075c0eb1f951c360b282570e19361e037825d0d852fe61c98d8680c303140304ad78cde0d4c561c6010d4110062008ac3080a2fe2200c3fd08022b5a5e5c2c518d2011c0844007800e36fa43acbcb12c5203e5cc8a8d024a2d6a18ec32b063920364a88835020222f2384c709101e03f4406470981f203ec43a47058a462902248c04b07b110ae21e84910e121c142154491887a1242636c17901e5312e2ff8c6c863b312c0bc831c9047214c07e88229fe703f407d8826828f03bc0a34fe39ad2042a7f0c0d5007e01a2562c40507fa2b127efc18d18e53f260f9820e9e8f077c2264e7f8bde39fa799c18702b13c2628085728dff03e437f4e7f87924002727c6551ab138a628084be98fb178463e4df9865a2d8a6f9c5311bc5377e0398077044d158629985609b9b029c051807900ea3f7a6e1c1911e1135c61938fe09a7304dc6304d0180f201dc6fc4c5d961e0792626cce70bb50d8e0c3836296fb119c6e64b7380ee01d41568c4a952f191c54b4b6d80ee01d41a98ec896d7029c052807900ee370a5b4c6710b1239fa5b3c0a71fe50c8603b807506412d661978d3886430c9c1904b5380ee01d41948d708daf19b42c486d696731a243d64b378a2235d258dc2910bda18ba588c3c91c5235922c6c66d0b192b962978ae50a510ad62c18023043a0ad43718cdf189611c40a28438961f01dc03c8cde959b17c41e78acc95ef087419585c3049a03440474af1854603dc15d4aef84e61762569c47119792aae55588e0958f034c01e4ab98a62350255bc6510caa143a555c3af11a52a6e31c82b89517377c2ca4255852209220f5c25503d52a261cb8452950f04044234a8590d204044f54a8390aa03f4412428b851607c41074a8189fa276253bc2690c4d29d633882ee94e7179c537c5890bb10c6e0b78cc084d70c6c1358f3294db0d6c08c4a5f8a42155250ac1f30e57182c2c4872a92fb19543fbc2e705d605f47e681188e5719b42de470b865e0d3c69c46f38a5e1c7429446d78c1616ea36ac04101291b4e3058aa08d9b0f2425e426988ee09a235ec60b1d2d173623b846f1a5116be1ec850107a9149e15082ba86fb012425e41cd8a4e0c8a0abc5f1202504b62f3821d06420c7432580ef06fa1772094c5891fc5001e0ab81290259000e116800700061b7c35d86af0ea607342bc83a70b29124e2f785a888f3038c073852a889b0bcc68043738bfe34a20abc15702590db632b864e8687285426f89f0868319147e4400188d60002128c0b900c1085617b819383e6082209ec3ab0b2904b657b815115e104a60aa8b7c82471fcc3a481c50ed50376091812d01b704845b640818306020425d857281b3008408340cd803e0f52041cda5044502060c1857301b604a405d80cd12fa00c42ae835f023604f458d806b0caa351c2e680d90e7a32bc743802101ba05840c986d50dae1b4c36686bb0de61fdc04180810a2a10ec1128b35042a2ab421f8aaa842b01ac16982d504a22b4c55c842704290946035843f158e2adc23082158682085438683431aaa1caa10ac25104be088c54d40dd95122a14545805508c20b4c16a8a871506059412f8c4c81b302ec03d818306be157453c8a751c32118410a816502c229cc536836d06e601d406c8a6f089a29dc21f80dd0d7a1c2c2478493000a186c61b8a80889b113423785251be9085601880bb03261b5436686bb010610ec21f8a7708de37d428a85251be629b209fc1790632346209ec12701b7060c05d80cd12fa0d7c2ae856f0ae6140428185cd166e2ce4014813d0326) (ReplayFast.packedGroup 6 0x32c57d40bd817a02fc5e24afd97fa30141fe8c0c95e701ac0388af28a4314842378fa4891f028c5a9835c887f2e4457e815316fd021622f843f091e328c04250b38a021312856cc2309853f7e3278fd3894e12940134e438ae605d42b54d1ba06e11c43714b39816210e2422c93712ce42545254735929221140c689a48dfb179c2c8821b0bb10c5e36386fd1a35051e03b8734817305e418b8146800302e40004901920215044734b358a6e14cc4ca4a9997ce29ec5da4a73916622d455a88b08e5b163c21b85de8e0f10d4396446588ca1c1a3d6c0a7086a14b42978c370c92177a396c5450a5909a635082690d451c7672084e5134d17166f1834f05e22a62068c62f08ae034418445439c82264c27d8a08899303c438e84be8613115c2a1845282af055c42a885d06621d44412415782ae2ce443841578612055c1988825065620b414f84c9108e140472184c48993132443583090b8a212c1d5848317f51326264830990ba1eb424d8331104a0cac416829f061215d42c4863d0cca21ba184c32f02ae17143d68515166a217424d8331104a0cac416829f0e5a1cc441a86890bba084c10d8309067621cc3378a7310de3f4c3328fde9fa71a1c1de83cf1fa52cd659a8e531be942a605080b103312b6e2388df48f5b055c195882d065e20d44328adb0662055c4328825065620b43d6885ca123086c2c88ff495b70cd419d8873104319bc2a386a28f5b127c6d781331c8e1e5c439853115b5171634487ad065620b4197883510ba21c42e288730676208433186930d2a17d42a088651f1f10c481548219f7621ba2e2c82110d60cc4412832b105a0a7c42e85c510de199478ec7f91c3a2b061d18f1c8b8b3e3c33686890aea182c2ec823f08b607cc1df8ac10b893e3e0ab9061104221ac19886870d1216541d1845b047e022c8488649093e12847c750918cda130c083858901c931ae2518106966f128c8484821879213263448820898f1b343248d6482af131c2648d5d0992055c43784c710d221744238b3710ca126c2998c6a8993131c264825510e1132643584c7215221a41988825065620b414f885d215a1324703886ea15b2094856848d108e0efc78e44c990ba0cbc41a832b105a21a4198882516ea132443950b18f0a32fa264c29f14e5131e854832f106a21a41988825065620b414f885d10963ef44358b7510e62ce443884871f02159429884c709921fe443790af8c16379a856c567098e1592855c21b0b2206ea854c32f17ab2f5441a4b3787922cda7efc7f910d531ae2708c6a8ea703e47ef46ed89e2401a36ec7530dda1b72853c3c119f1429632e88f6a1471094850c60b1a51033600680cca13f03e44175099832242646314a738c1632fc4fd8a72a133067c2b14ff3817e4262733c29107b5099e1ae82671ccd215e7f9885701f2238a1f4c6870d12034c1f44f5593ee19da76ecedd1ea9427602e84210eed426e0e781d9004d3fae6298feaa13310fc22f86b89db304dc76c509789322b52541ca8301f603e44704f4f866a0ba25eac19110d11e5607c87951b412f3e14f8f4e97872f3c5e1861b17a942560c38fd8a127192c1588f54a123022c083507b8346130a3daca3b0f6a21c280cc82f032220fa7dac1511fb13e9e19d8dae9f1f182c53f4f35893615042684e3d9f3228d26c6c58920f504b6195812c817702ec79a431386de0c4a31fc63f212135762f98d5c8e17015c6c646c788c24062128c2f70e1506ce0d986c6805300a41284a6784ce299a3a5c5e10e951d7e346875e97e319cc5f84cf98bc633e21b9c5e106e51bd603586f487a7314c1e942ab8bc20aaa662c4651f1d19a633485bc8da305a43684717801e1c5a5f8c65b1f692e365c68fa687330e3c1cc4ac99312267c29d8996958330c422b47258bae177423a8724957f033c6624a5d808a0e4422783d4881f02f471e440d86de1a2a203c64514b910062068401080e100c1ff8ac0881b3014207840d08122b22207cbf1081e2afa848c6430c9637da847c5ef0782114a654c4dd18a90c4e1898ca8a11b13f463a508b8c760c2a7afcf5f0a3117ee13c85fb0c3d35ee2828d7aa1130bdc83650878c0e2a82842c42304861082374c1750dd1367e3378f17055a0d4c6cf5083826e146a840c1f31cad41fe19d8e5a997717cc6954c89892e368236fc179029504f62bb813c8d5f03ec65d429381f637ba0e5c32f052500ce1e883d7008a115a001c1a500a608b4019806b0dbe000c35d86af0d56322457881caa0fb01fc11a507b8c1634a42ef85e7036929b633782e714da0baa83cc4310de6129c08480490082377283bc4f713c141d62ee85d704de185a64cc5f70c392e3627f84eb09ee25e253bca770c5d2d960378c98857b0a7c15e4a9d971a2d940908a9c8d030b1432386808d2f17dc34b50738aee371a838c1510ac541be1a78c9ea0db2a64351506b86922a647975069890e188a2d4c5e30b5127ee19a89fa9baf17d430d8dd70d4d3e2654d85969b8315d43188dc10bb1336e2db8cda937f3e244c183ab137d419e14a8386a0cb011c1064cd38ce2334a831cd5509d61e4a2b0c4e10ac14186336854b0c2a1a7a82fc3c109252a661c0837f04d21a8201ac029006600d454c505d9a0e0fc282dc01100420422678c09f19e1237e46388bf075e2302411c82301f6)))) (q (q (ReplayFast.packedGroup 6 0xa7c24d8c8e8f9312641d787c59c3a2324421810109651eee48b897f1356231c4c68499053e323a34ec0830f261e743c983d10d3a1a623c9c5890c16177a34ec7850b1a0ebc5e08793170a1eec1838be90d3a177c2ba85948f770ebc48d8ca912251e764bb801712e506de4d780171355020e10980830f461e74328866718b61f1c6d286130b96174429882230c9e403c14e81b712de243c198c8bf1bfa20da0dbc699036e1eec1988499075e387484189188f7720ec41c8843092e381a0dbc1b710811e7604187a30f3a1ece4bb896b12e619743d4c67509ba25b23cec0830f461a643d183d10f3a1e143d48911026e2e145c4843d17151ea61d78b85026e1e1a3d1c66d11b91e763c2858d075e387442147879c3a24623c2c7a312fd1a664cc897b13363b1c70e458d930a0c3600b89808107084c19a8785010619443338b330bce403c850830d12de243c6fe88be861b16344cc830d12f516360db830d066324446fe88c0861b0ebc70e891919ae23220dbc9171bfa231a041c78504da0cd4109830d0662088c0db858d01061ea22c6c58d0d0a4282041c26d044616440db86990bae1a1404146998d3a1a645288a550a2e2962198c335061a179c3ce833121421e1c3d4c99912f641cc4cd47878f0e1ea46fe89108f5312640808ec10f4726bc4d5878d8cba1e32186c96f121e04dc186479d87a2013452a8a53087a295a3c2c26d0f0a1a142f380838cde020a3c9cbff17ee145c5c2478d931a26bc26e86748f0f233446088df1952230a3c2c26d07a21e1c11181b9036e1a743c286988f0f0cd4109900f1052335c40d478594aa294452c8a530a2e2664763897a810f00047ff81451a8210c42f0831919b6176c61b808708ad1e0e10e8ee5206d1dbe1e78df109851d9e3ab83191ffd1d5e2f28431206a176c2c48cd88e8b3504324813f886240d409f852c8e4726147cb89ae8e3b00047e98b6f004d1a6e2a386490c8614a42e783168cb7193c2dbc0010b6d18962a3856a8a872a1c4c244898c161f4a18bc5470d3d0bc60008f9e84c300040e8858b0b1e3f7a075c60b0dae30c469440ad8b1e3522055c71d0a85026e2f08da880b71a247f1405992261374488404d8bce1a2a00ac3b90979002e2678316800b03ac08c40018c4a013402d8059002a002c00081070912001202bc4eb0dfd001656f837705c9000602682fd0c4a0a5c05680ab05e21dbc30b8be7009a016c02c8e5705fa18941bb800b01361894026828d011a015c13080051c1a2c140008ab284c3016c02c805715390006130800087670e241d9462580b6015c244820e8a7b17946b444cd8bd6345a244c2f7009910862448c9285e301341788e0481bb137c62a40a9837a2a5202ec1d71c1d0136054805d009a037426b878281530374210805d899a0374054853d01521d5c02e87bb01fa0bcc3b3405d899a0374054805d0f76037474687ce8b7f135c258453d85e614f2283c64d0985133602680050f3a037470a80050f46108626b8de4809b1084026869a80bb0bfc312404d8152141c02682ff009a1f1402d805d084216fc2fa84cd00ae1f3c0c8875b06d6202413a8e110416075c3a245078842037426b85070a021f3c3dd8497203e1eec6da876688433bf406ec00500ba015c06e842118521e4a06ec05d0cb603743c28ded000a015c391478580b601742df80ad0156334a3bbc1df1529196e32d80050eed037632d800500ba015c06e8e1108421e723c1cd3f0f91037632d800500ba015c3c180dd08421ea206ec00501ba418c7284783800a31043bbc0dd0f39196e32d875785f602a232dc65b00ae0174002872388421e8a34dce151ca1196e06e865d000a309c3c944cb8bea3d4a06ec05d00ae1082054c76100ba016402b8015001602a406e84ab021a049470c8e250ad2132c3b387cf01fa2c3459f84cf168d132e02c805700160054255810d024a135c6a8869a81bb03742658c290f65132e06e84cb01521c8c29e805900ae049407a865b0d3730a43ab465b80b6005415d829d14d9037605487230ec21eec06e853d8a02013206ec4cd00b6016402b80dd0cb5132e05487230ec2133402c80570a7a1eec26580dd0eed132e28084ca8a7b016402d8fb71d5a2fc433c84eb0a7902a6054869b1c362b7a054c0a90136066234dc0a9013606643918761099a02b4054805b00b2015c4078e0d0a021f140c88b5b0f061f3c2678e1705ca382c34d85588f07016402b880f09ae34ec7054723899a1c8c0c387768eff1934163477780b6016432dc78505c91896283804c899b18943bb87830cb602ac04d805b00ae133410781bd0536076c3f3877e8eef196c02e805b00b22a5c75546258c4a1e0c80f87770c4a1e0c266805b00ba196c02b820f052210740d985c0899b196c266477b8bda403a312c65b0c4a017402d8a988c4b196c02d80590c4a0cd417246258cb640a402d8057041e18943008e8b0f1919f61e18cf88cb7196c3c687770ef61e1c33382ff0cfa01323bdcc290ef5196e4008bc50f0e196c3bd84eb178a19e43c348019c2a1e1c400877a978b1ddc02b850721392e461948cec96ff127c6124ad9864e0d2479b906a959f30b42ec4115822a2b647188c02958b175c2ee826f0105045608a8ac5159d2bee1e08ef8955332dc358490180ea2aa2479cf3d120223ca05ec0bd15fe) (q (ReplayFast.packedGroup 6 0x20da165c2cb127a0044198883913061f4c460883901f2061c3e182bb02b20cd414e8133028237fc44447d393060a9c0c3814120a622223e7c0f91ac10b2e70a82ca8f93151c73b478d86561e323e2c18706d51e3610e8f14895b38fc2b742cb8596136c25682cb09b6125c571878c895b19ec4c942cb80220b2c3e284ad13251f163e28ae30ea223323e2c65719762b8c4db894b108e223c3d4c18702811b5e2a38d40859702543d4899312da0ebc36b82cb11851b5e00886d71c3a263a3d4c095171a1ea23ddcd91111d1ea624b8e711a7e25da36bc2a70cae19b4830905d0dad1d5641d875511851e1e2a38de28a5b24ec81c893e860319bc18b40119c2a004202ccd190a5900460088059060226143c38de30a8e1ea23d9c5f318911e1e4c287870f53136c4c9879d98aa0e8c62b4791831a211a3c6cda1108d1e1e2a3894b0cde1a8c19a8e3f20091b6649386788cd319bc334430186021b640084059802201644c283010db2261202cc0590f0e0c044bb89a71eea264a3c3c01100b21b6400889770c4a135c73989928db33bf431246bd934226bc64b898c80b302544bf40338cde180418b40119c2a004402c80330d7a1b64488897f111217ac6b48dc511811b665c6803300b21b644ce8de5210e266a36cc01100b200cc24c85eb04020e8c6f98f5e8d7b0944019430d9be6420a019c059006625ec488898510720c3417fc1371bd231ec29883352116146a019c059002200cc35e84db05fe26744a089970db220f23b8c5eb1b511b660c685630a6237946f4899a85ff126436c894b108e269c09b82010746147c17f8d328db31b6441781371b2a1c3e2988de91bca251a36cc49904020e8c6f285eb0db204dc841851f0a6210946f484551cca268a36cc8430c0e1dc463d46bd80b200442a6c0011b7a17ac300862b0d3215342a58cc68d33180468546818f8219e2019c9150932245402c80110c0200ca2e2c4f71b41016670a805881e307147c4405980b217144bf898501e223041288733111103c63c880f08cd300041a7908881d7179407545c580b2025425685bf119a09444478aa1038a1f9c30589b28b7f1e9c078458da046264a256cb8d0cf5110e337906e80b30164198c9850cee197c4bc42ff80f63dda165ca8b036f3584256867a827714c48414095935e04ec33d405980b2267404a8d6d13ed02564eb867480b3004404a8059036e0bfc4d9860b05950bfe24c82ff00650c0626d867a80671b6433785e50d3e14c428c84250066114a17fc60b15c6263a0dbc0590fce06f400b89b7129606dc165c66f09321a7c2989083108d06de2fa8f530c3e223c13a903f108e01ec82081371a8a233202cc91b00b219ea04ac999036e26ac2f290a1084a126404a8518836f1e344d7414f84da06e42908b32815b33dc056874a81e30cb407840118272004209dc4f7135d04e62f08d0881e3000433785c4810704e409d8c928023004404180f1036e0c044ba896b12e225cc2bb814f12760b2c3dd8ccb110d0b2e34480f112de126417f414f800225bc09980751b2a14c43f38e970f8e06f42fa8335029e3d4c6d7800f0046038c44382cb117d0c06041866706620c0417c893c86030cc44bf8011010603c44c08577130625ec0db81330d3222243d48f530c7617d41808cbe8663004404180f106620ebc3e28331075e1f4c04143318f92020a180c335061506de008808301e21e1c48740f18cce194435e858901e205ec6c4864e81070044041860b0b1219b434f86a1030203c40a78d890046193c6a486850bad025629890ae81071ecc2c681b7075e38744cd89b3093216fc25740118106192434085210022182c6c686688023020c34085210c921254008896f12e625ac48780951276332c6f68301110d02564ba82ff0d12175c2ee85f504263d4c443900f0661004634087870106148424a84430f9e25ec4c1897f130215dc34c88890f5224f43ce88890c26172c6cc82231ad2004446080950e1e20e23d4ce1d1ec610f43d447cf8d021f3c1d788010f891f3e3e486808f3b316c62c80211ee11e1e48b878712211a0634087858dae1cac6158d8c8d031e74340858c8a4319147d2852119f51a0604184950f0a0ebc70e84af136616fe26e898e85ff25c44b985770fce06f417f88bf053e18f4332896c85ff0bfc166868101ea16fa3c3c3af0f0d1f263e489988f8b38744cd40839c2a020a3ddcd69117e07142cb47a99ea63d9c28c470f80fe04dc57646998bce403c3dd4083810630ac34c897712d61ea432e86d712e51a660418c2b0dae1a6234ec4db0ce91a6604186990b1a1a744d889ad137e387234ec499084a1e141d7870f1c3a268c100851909ae3e6a041c0830f261a743e2844312de25d44b5888712e612643e7893b1bda0c0626b897112d612c407a87e7037a071418088bf065a0b323e7c9711ea61f9c2fa81bd038a177c2ed8809117d110e3c987c50d321e4c3e7880113062224221893d000226043c886670fce0714460832d0b89110e3c9898104fa3d8c70e8443046a3d4c0de81c50bea23042ef85db10130bfc3258689058920061d787d39d6e08023e7c97f0f9312647b68ded118e135c6da47c58bce403c2ee85750f7625bc487896b12e225cc45f896d093239223ddc7bb133225ec4c48ec7092e1f123ddc7bb0f9224444c088c112f2) (ReplayFast.packedGroup 6 0x17ac068483f820a20fa2acc55902f614ba1bec37d097d251e2b588890ae5250e27f8994927f13dc27588d6927703e448ec187029d242e2759076919719c40f98c4a917713ac27e8a0a8363127c0d842cb859602d2446c2e705d605f42c48004829b038c0a6488b9bc611dc55046158c2a0832440cca7041d2146683841e907f040c013483d832e0bdc14a838490770d1c531482f8936150484147a58b1221023bdc417098506c632a8ed103611cd61a382f71d091c3e832810684c319bc1308d9e8c2b18541f681f30ce20194033880105ce0bac1ac8cfe8c2b0fbc30a8e328de3162c5a746d984fa329235ec19720cd18ce07181088c13121c6c145bf959214dc2a0898a8b1b31fc48e40579c2a015a2a6c17705dd142e0d1800080bb18042f0805d158509ae1a483270cde378c550826b10a10c5e6128149209a41ea17fc49f1f25015e02b90570021053e781815e80673d242b140119332004401989a71296061c02b80ab0ac614c434c40339332004402b80331286062427e870f0ac500ce02b82ff13310046008899900ae195404a8033029e3bdc18b883d0616233218bc2ff110222ec0e2830b81f20afa0a7c033133200440a7894b119a246c0c380f906160562019c01100ae19543bd8033061b0ca46ac42ff830e0d9c19a8c29002e31ec4c740338022015c32a866f0065053e4cc80571852005c489898f05fe19b43038317131102b63048cbe806718042f080330a9a2b0c34f805d829e02b202bc0570cfe0172185c133026e26044ce418f874603d4792412d936e30a44c8405d812a015c008899900ba04b446680f9057e094441e412d8cf619dc26b86310c66196432f8595074635d4096830d12260c9c79785311e32146a096c7cf1189017602e85bf00ad017602b80950cee18c42cb81bd169d015e0968ded0b1a04b46f6805700ba26dc4d284fd0f4901761858057025a017434680ab031d01760ce90190e6a2eaa02bc05d1332142c4db88cb00ae2642285c30b00ba26644bf896f0f9e061c07c836702820aec0ac83351ab6223a02ec6f100220c2c19486550d16266402e85e70a1501760c3836702820cd444786a900ba04cc07a815886170c2c48586bd1176427c37246bd825a3614185858d929630a449f430b825a37b4185455f8a5a12fa185c12d00220c2c2af891b136e269c4238ee704fa223c82088cd053e0aec07a87cb0b1a26722afc6bd025a0c2c00886d9128e19ec33b86310c66196432f85951226262c1d18ee7031a317c6ba83351312375c841855f0c391b6641f8c9710751af609686bd0617004436c89990aba0c2c48d8993105e2672185c0170cee18cc31a865f13ee244c4c7813721060c2c298833520a920be24d8f9b21051cd642384fd107d1bc64b589b68db3127c3e58e470a8e347a285c6770cbe260c445412d8022135c0968949105e142c281893f128606242b18f810a6214cc49d87c70e8a2502285cefd129504b600887350db2140c26b86f10a16268c0c38367066a05043e3812d11191bc600886d90a06268236cc9990e6a135c36c86f10f4b19ec4db46f18d1a063e181867b0f4a1e844d381870f1e31d462f818f06d611fc0b682570de11b6626b86d913321cd426b897f8022195433d81870282223c4bdc5e71a551cd64bf8dcf12f5142e39a850b1349268e0c68f6e9343135c41f90191edd1b6636c89b69333211c614883a930709f47a98a9f06c925fe17d897b8a22135c4bd867b129525ee4bd866f12fd260624f8e4692ff19ec4c98847030e0d9c19a86a30a62151c69c899c92f719ec48d443f81e62d8c013428f84fa10fa143c287051e02d24bcc6a502e61b6a005cbd9160a2f8c5ee8b7100162f5a4bac37704d125ce299856492e314cc6e5496f919a13ac461496d935e13ac4c6496b924e309c4c84947934a325c4c849458dca233249ec7e7136520f641e88cc81ab083406a8208923308347f0820881ab0354034491782362dc241ec1c5111d02564d78c2913190046008809506430d2419083270cd10cc614a883c8597065c2b940958662135c6f680950596261400b89810bc23e2a285c5631eae317a198ce1500220b2c04a89851bca3e344c04095812a142c1984001800242b20a3c001028d24060008900922300047ef490f80023f4a46fc00115b109a6000826891bb000484d47ad80021eb2392c0010e4923260008edc918f000484948bf800241b2444c00114ed221e0008cc684430004110460580021812433c00117f1210e0008ab0908300047ea483d8002332241bc00110cd20a60008c4489db0004276480980022c4a0d6c00103590aa600082a8900300047d5458b8002162a159c00105651f4e0008d928e8300043a04795800234ba3aac001186d150e0008c38816b000405a40278002009a296c00118450cc604a83310a5a264c3aa898a8a5b136c69f89a7119a150c6be433186620b2c2e28010866314b404a84db059600443ca833113251e5624b8e71066225da357c5ed1f1514b635e80959c2a0b2c0088095128a252c417852d0b8a22ec7d48e770a8e425c4a045c58cae2e42198cae31bca3e344c74095812a0cc442388cd171a1e52198cf4b10361abc461409585960044194865719da02541988723108e03ec0c384b302b2125424c81331c8e2672198c4f71a4219e41d786330b8a))) (q (q (ReplayFast.packedGroup 6 0xb04066865716ae0d3408c82eb03f204846238f6908392d5e5ab901705d128e64f589cb146e41cc51c4cfb9e7e14aa66dcbd717bd331e66388b4834b0e140d286e90e3906960d2838499af27c42788a3899ab2ad4517c86f13e2401c5174cd3939e3a0c4374cc790e628f46f789d4981328bc6d589f082432acc5ce812116e11bb643889f314621bb451d4bd79f32412471e853314390b3601e806900760b325d7c5e519952e462178cde95c330245eb8ae096af0b9c0fa838495bb04545c883ea92932d5c4a48adc972312ec80a4b35908e25dc4c28ae9111d262e4358a2b200e27ba4c4c3f302291e6e3aa862a8b7f37d483a45b9958e2cd20f5c9b712ee121c4d340cd85fa03320d2d04b0d5103365d7832d019a07ac14a80d3070d03365d7832d1c9e2d3c0d281df0b7214f406645b9865a2ebc0d281d10b7e16e41078b910efe008c1968657054a1e6c43345bf972201e41c8877e8b730a240fa81d103be0cb40d28b910cfe2ebc6fc84431316332408184bb1f46366c4c88cc70bca03342db85df1afe15ac1f585be834b2d3c5d7832d0cae06f40ee81d1034a083c4c48df9054a16e408180790b6e0bc4327879b85be0dfa2dcc20f19f216e400f83f5022a1e6a2dccdf902060a94196865705e21dfc2db83a10c9e16e416f90030bad26267e481a593120cb45d781d103ba01e43bf8433052a19fc0fa8289016a327c21b80231bf20d3417281a5202e32bc2b7498983ea07440ee8baf065a37e4221898b020633246cd8cd3202e262408c4cd3854a0bac203864316d632141d0877e99933a1c1a38ca58e7a0b92642cc3119a52e865d08438977702ac5f0479f94561504507479b8f361f9c3cf44c1990a22d20d2cbaf065a144426081030156110c0d283f70162311c08c880e834b154c2008cc88157069405545bf80ae02ac2df855318251dfe1548ca4834b39040d244c18efe13025d7c2fd0cfe2fa2581cb8d17c108ae5818baf04562eea669cd9d0bbd332e81785d8999316fc5ef426f84de088a663cc11185a40bc2c78c3e982317642ed80790b6d2cd638082cc87af01241eb45b98b723672564c2fd17c12a066fc8a810c663a1a4d4c023002604224c5c32d054a19c4173834d054a19c44c545bf8b7e2b2459a89a897af1014608440b97ba2acc2058bd6995328645188541149507ae01e8069020a0b320d2c4fb09d22822001c1a5000607aa503cab317ba10145ec42c5858a281a652c83f058d327e19682a50ce2327c1a681f3131528f651f818910e528ce504818910b9286e24089d2940f281c51e854114650b167b98a1b1465068616282c7008e0682651c1bd0fcd323e2468e58990315cc7218d0e8b4b0f0c2d2476d89d61db262bc7630832390c6404c5589d6227a625c4eb14212dee3e58b7b1add18560f98614988b3e9c7da86e49883326c2b94c398a623b0a210c3a7084113ce2b98c9b1f21139e2ce84be89bb137427984e711ad26f67a189bc986f02848424c278a663d7a588c1bd01ea2c42611c0fb01fa206a60cccf10f29261e02b898689270f2424945879aca39fc2c38b109797198c79a439d88de0e72586c64716191e0e1958782956316145584af380da2bca5bec4a11f29093612685d88857117c21541e980a607a257bc05516f91c361528bca88cb0964232422180ee0882063c0c70e190e761ce8fca93af179c57b434393ae0d0a276cf3709d930365eb8bd907fa2f725ffc55b0ad52fe62288be0961b19345868e4687270e4c5fbc04907b12fa65c6850f17c1251e2f58dbd128d2f1632684a30942162c1644bc1971636ea207c06b081d2dee1df8510929304745bd448f814a123a0bec2a50ce20bcc0f982e705d605f419689489723077402482cc8fa7135c2b9845086af11442868be086ab0d5c1aa87d285e30bf4196864d094612841784b8b878a0ed441f852d1c5128160ed828d0421236e2f78a0489df13bc5c588da89df13bc7574b8b89de3a62501c4fd14052e261df845a970b011c2624b6f820e009c1da800096b717ac1df89b1183102e605c8179021e0b1a2a4c549110d29de0ca8a7687df0fbc2aa4ae980fe2ba226ec8c109ba230a5a3c9910f952cfe2f98d16961b151c5864b1399d615ba586c0b90d452ba607d8ae895db194c66a4a5182162ba22cec6530b3a2942575c67314b12b7e32f865d11d50016819800495b30fe4671869e95630eec77c4a9f81ca04221c7c5811c120e3c79042d184220b4410540ad86b202b21e7c3bd079d16962808dbb0b4a128454ec4a3153307840e9802694a70d2c17245a58b4a192425e45878b0a161c41f48c98be223224bfca5308390f3e2c083cf12fd2a5e23b8e52950f340c2b74a778a9215ba531cbf114b32e3433c4a5787f210724e1c4ef1385295632f89e0882b10540fc8e0894a70e5c22a4833830e20ca528c4b70c9d282e5578b45024e2e62502c3c91af21b324eec66f1d11276e27584f713b5275e27b84eb13b926fe2f58c19077e09544d8c3971dc526b66148a04935709d4789436997e219e20cfc563033e0da24d2c327068e3ac24d1c79708de26424d0d01705c906e60dc85da933335bc57587969323127c379498b92920baa4c4c34d0701260e04e8f4c9303195424f864e92ff1954296884092df0d6405a496b8d1218a24a4c2a505a6046407082c681a3) (ReplayFast.packedGroup 6 0x7f4798476d80f20264184442f8b6e10bc013469d8ce61a72396c1b518b23f7468582e48db7392c7f6852a8bb304e40f6409b99ea026a23acd4908721a9405886da83db0bcc15285d919d6336433d82f3017207b403a807716a61db4247904283db07b40ee81d1037a19ec2ec84d70a5a12fc76983a3187e166c33984ff12d90c6618c872c8527028c2478b6b02323fda0f6c44d0d1217641798d670206041461e8cd90cf6135c15280b9034a2dac5fa81ed052607bc4be81bb0c8a12f42df80b11aa63d02149c105020606945b58829187e2efa0f6c2f30bb230f46b38105020633642268689034a2dac5fa867b0172135c152849f1aea2b941498d1908ea0e8c0f681ef1822087c5368a031c3a26b627e89ac99b319ec05c82f30bb219bc26b82a519b207440ee8d21003602640518cdd03320464697c1f90241348615286570eae14b408184be9a331c9c3e58293107d336633d82f30bb219bc26b82a50cae359c226810502061a243ab807700f2028c2ed85dd05da19242ba82e9097a33641d1856b0b2a280a2ecc2a505e6195c690867103e6223220cc2a505ce02e46b38c3d194e34621acc66f06b207c4173427383a2243c20c858a84db09cc13685d89a4319ec33980170685347e26b862508a134661758d0b8f56081a67ec5b7004e0e7c2eb85dd0c26088a675c67103e616244be4cdb830e31ca617cceb15752fd622686891ace0414217883f03de03541df85b9041129b624f8dbb0b5e2d342b98c2f040d0ee66b38103089a19bc1528657077220fc0f78a6c87730ee41cf8d2c96f7127c09f84310de62dea506c65f0cba28323abc66f0b6e193c4be81ef0a591546152865720f210c416481d104de19243218fff1a8234942a88ff68daf15dc2d94261987a0ca45a982a50cae098234cc5f71ea5154659987568a9f19bc152865713ba151c1808db30d36016448885d303a23fd21d0c4bb17ea0e8204dc6990aa2153c04d405d8c02017434f413f8a8e1a6c36b813f1d7116f6336860b0b7930562a38e790e39026e443809a97ab0ca460a41918322061c4344b519dc22d1a35ec6bd17a929ae5a88a6a99af36ac25a83af139133562808aba8fbb1f746708d4c99971af441a4cbd99ae28ba024c04900821c1a386ca1d13ea137c3864c9f830e205a644c07f046116f62c48d8b036a16f2642c27d1f5930fe1da883e959321cc45a8969030e2b2260ac5e51a2d0eb61d68a4487370e6c20e4c098fba0fcc01289e0980740045f64bfb9ed60e6e1cb83f9004a0e6c155462f8c5e14046404a93908606945494b4d80ce105c55dce43033215ca2c8cb4d173e049c55d45078a0e130c0e881dd0ad906962c881a4905304144144bf599c2394c1fb43d793520f5a0f6c5d3205e07b40dd4bef962601a2283c50705912fb65e284c297d71b3c2b94bcd8ada130a5dfc3d5034620242c78a9296133bc410345b99de2116a0d2c5b7034a01dc60842cd859a16e45894229845213045f74afd83be16a255ec58f085d2a4e83a80b301c5171e04f80a10c2d06962db85d10b8e02940d249ed8b3626424f0c58f05550ffe57e83ff17f6100c5fa440993da278460e89e887ff10241ff8c02950310dc1d049d18b36290a4d0c9eb13e6121c4e04405957a2fb42028bea8753202c1d489ee932324cc5218963148a3eec52043ad8b361f9c4e8426f8bca33f413785d687530ea41d689cc90170eac1d689c083d730540f5470d943a27d464488728e0f179422d46bd8312061c4b045ff8a5a2f022b6c64916d614b2114cbbf179a08a4584453d8906360a23acee113210fce1f98dfb0fba02cc0dc447382520dcc2ff8eda8557178415585d6872b202415583948887008c20cc43715c90cb6057809d05350bf61fb8a93190902e622180b885e33b142584293886e26420bec2931165038e1118cca817331f46fc8b4f03a202e40be80e285830e8c4d041d793e621c48038a3082fb2d4c1788a8081c702e429e8b4f0582077c19682fd0d7a0334071817d0e1a068400d8cd117160d341a580b5083211cc2b5417d81c602e41968b4f05fa19fc0e8810305e2075c1bf833502fa11b4402880b156a1fea236cbf10ced075e39380a7014607d47a083770ad9038e5a781df03ae02e429e80cd0cfe0b040e8832d05fa1af426b85010e1a068464f801b01c633445c58335069a0d2c62c80b50e0e11b41c3818306d229cc5648cd50527274c4f9829310e111b60fa820305d61074321847508da177a5c5c37f03ea0b925abc34318112b264ea89f5052621ca4d0c4b513be27d442a89e7105e2482178c0cd17160bc46dd40b99bf231f405c486788a21434428c55319b51cb63968cd90e391bc64d08384834b163c6088c3f0c2d02e605c867f08a2143456440b981720d1c5a98103169e07740e882fd199207d40d240b9819a02e408182fd193e2d3c0ee81d10de2191432184bd076a2dac01346f185fa327c5a782c1019a2d5c1a6811905d607e437880a721091bc60e880cd0cae1bc44338850885f411c170c42f19f902e60668505097212ec26b810305fa327c5a781d703a20cb468586430cb234641a68c5901720b8467d83351a3e0e1c6238cbd0bbe109433a8bd70d2a28d450e8c1d147d347e1018377024134663218d0f05ca07d40da81f12006332a687d0170701342e5a782fd193e)) (q (ReplayFast.packedGroup 6 0x38a45eb8553033a0b341458d571e62180c0fa829908720aac321903305d6123c67f42cd874606f454982cd0aea386408b862f05ba16442cc82fc8c5f220481942cd81c602cc2df419f85e6017405c82a50cae13cc0818105052616dc0cf85e1072a18bc16647cb97ae154c0ce8511015626fc0c88ba8872b25f432781ef0ad90b36179805d03da41040cf8e150bc2302427981050172040c14985b70c8a19641c88395097a144416681b5182217d41968f3103fa0452196c9b913263c7c4ce42fd90ea2912166c20d0e022fba0cfc05d09e6041405c82f302060a4c2db90410eee0a940f686570f96074417e856d0c9e19ac0cf8bd70aa614440558c12833f0bcc02e866b058606f48208105020607b405c82cd065a0b8c090819f127a26ba196c20f065a329c7a042658eae038c04f82651f411f2e820844d0d1203543abc1ef03e2038a279c2f320821ddc6348d670d1207440ee850709e62efa376c6ed14da32f45408577183e1d5c4d084f11b8e272a3abccd71126268460f44b38b3218dc2bb84b313e118264b1894d12ae25847ba89508aaf19242c783d50985153e2ee85d70c2636621e9c66f05d232bc35142c795ea019c66a419f98862b7204dcf470d12195c1e9855680bb0a941798dcf058e01743bb8609013602e40f689e105e61ebc0be8b4d13522fdc3378d1f112609f42a78a390322067a2a7c54f060200ec52b46099eda02e40f682f30f5e0b2474882c715d2077402e854f1a3e0674286819117310f660ee8cd107b2007c13942c780ba0bcc32b8727058e040c0828756858f1ddc02e82f3058e1a24684849f1ade1f2c22182f3059207741ea84171b9e16bc05c819d0e4e386469286088a1728cc66583e110650176179805d01ea142c4d4877717ee373c05c81ed051e27845ab8e1d1016015c40284d708a21f4c2b589dd0332338c1a14805978a0bc44f38cdb10a9142e02e80f505e607b405c8657020604143ab8dcf06b31cc43ba878b19b61f8a1a1c0670835017617981ed059206f40ef805d1b9e0a6e14787e7068628ba147ca0f1316137c4f7405d85e6373c17982c70cde05e432b87af00ba0d6434482c91d2207740ef81d103da02e4285819d0c120264398878b0e92201414d828e8c130bcc3d782c903a2077c0ee8e91058e1a241ac850b037a07b45f683a30b3627344578a3714861824435450b8cde07b405c89dd0a1602643988749100a0a6c0cc828f0f15142e32b850b19f929b651589ef14da36aa5e2c935123e248483989329783255c6db895094cb384c5324b4d8a1e015c1e88b8d07522ff259cc19110ba21a463288649613227445488ad1e72363a285c52d1782142a57accd50a0230da0bec871030e05f2574c885106a2534574895095d7221441a894d12be243409b807f15e929b671c89ee811f023c2b949bf937e2212449c89314da22c2572c567028229c2540c89314db225c83988ae94b3364464f836693c3258c4b2894d20e625424dfc835129a332c6f74179829605e40bd86a283db41040f649ad93ae01048224267985e15aa0f6c77703da232c1334809980e0b9a3b6c887049117665e284be885f07d4789441f891e243c36d439b883e100402b426783da0e6c2e2826687f30a4c21742678bb20e6c13382f307f207b236fc40701e61b7c17243f98cae0c4c1618cec862707740e885e1054a31a47898d570eda0a640fa842f0c0a045c20382e5062603ca1cdc1ed0bc20fe4404839a8d3b329418f439b84ce07442ec81dd07f207b42f0839b09e62f34317c2c31a2d0e6e17983f90172099c0e885d903ba15b4317839b041e25b40818293187e1a724b6c56d179a11e620b84be873707b41fc82f30bb2099c0ee81d10bc202e41018d9b08f2040c1498c11187e0e6a23cc56d08f212fa1fcc3f90bb219cc53143f985e6099c4b68b6103da0fe44d48bf687f317843138f6b13520fe24b6c1ed04ce07440ee836905e619cc5f4883f8bc22fec31348098652345a317c26703ea3cc40f644f387aa068c40489e08833243c54043d787f20e5c4f0436999a20f6442189e084cf099c1798c3d1ace17640f680b906d2041408189bf052610bc1c8c1ef01a90da6133844d054a0bcc61e8d670bb207b42f086730172195c1b4839107ae3ba45848f90872309241068ef11f22105c5a68bf886d30da46ab85cf0bc2115c778824886d326a483c8b5520b609bc327842d05c611e41b483d7049207f4842436989e63e440ce86b1101d087e15282eb196610620ddcd67020604142db82a5187a02e424f8443107e07bc0dd821f12d9099e1798d6704ce040c08280b90bb20a4c2db82a503da17841c8802503de25f43228479097a0f543178369002e26b24b6c6db1e820b940bf8d250f2d0e461798d6704ce040c08280b90bb20a4c2db81ed187a15b401382ab07221a7625e847989ae0da2133c44d05e6359c2ec81ed13522fdc133803b08f208322dac6490db63fdc6928caf0a5511e65f886731aae0fe44148a5884cf0bcc6b38c3d054a11342ec81ed0172195c084847901c226a482d85e10b6a0bac172864304ce2ce415545b593522fdc5f886731aae180c2da88290a1e1a745f5856a88f30bcc6b3810908f2038461e85d903da178405c896d05ca0604133496d85e6359c08484791352338c5fb85d917e207b45758829883a) (ReplayFast.packedGroup 6 0x1740f681bb037a077c0cf85510535067e02e8b7b03760bcc02e80b903da077c10f819f0516195c1618954833f0efc7d1819e843f07b40dd81df037a0bcc152866f00ba195c10f817900ae37dc139859b07460a2c0818cdd03f20452145cc690d12300a139c93310d629045158a0f026e0f845c341bb85e60a9405c805d03da195c6b3844d0d1206ec1398551135203d4337828f16aa193c2ba81d70b2a0e8c2dc82a9033a143422882f105163f1c4a842a98cde27741768f4f0551075e7d681d685530a3c07a85950746116c64d87d305170bc44a88855112e09f41b1427383da0bcc6b380f500ba02e41dc872706b106ee179866f037601720cfc19d00ae1444055819f0a163012136c5111775087e28083b7077e140462087068377077c2c3865715fa160c58783bb079a2a7c16485ef0c960aa41e685a6833f14440558baa82fb13ec647414d85e227c43f389ee81bb07e4404806881373ebc8424099813201a202ec09b0cae0c3402e409b81ba0bcc04d805d187a07740ef81bd054e1ebc5b0832903da02e43b0863306460c7c10983350299037602e83290cae356406e82f300ba30f40ee8b5303a2243c194877f086e14bc5b081030e3a32bc15380b906321a740fc817d033a04820bec05d01ba0bcc61e81d103ba2d840818b5306521dfc0cf81ed054e1ebc0ef85b7037a17fc3ee8419074627442cd89cd10d622bc29e89ae81370bcc6e7805d15ae017406e82f3187a07740e88b53182a026c05c81ed05e6017461e81df0c120a9c3d7845102fa28e40c88ae481bb385406e419f96a6040c29685b71d9505364f08a73182e05f206ec65700ba0bcc61e82a70f5e2d841948d5901ba07740ef81ed017218cc4f0831f02fa0cd452c40dd81ba07b4179805d054e1ebc61e80b906522d840e880f503ba2d4c2ff819d1b3e154c5eb89bf03222e6a06ec05d054e0ca41798b611d7a084c61e87af01ea077c0de81ed0172195c06e8d59033e278425989d1182e22ba06ec1ed05e6017415387af01722d8407a809b0f9607b404d82f30cae01741538c3d03ba2d4c0e8852d0f5e2d8419481030b6e1dfc75e81df037a02e406e82a7187a2d8419486a90d3a1cf48258d2e81bb35641d68213066a0d4453980dd074612f41d085d30866156c5f18be7195217dc66940dd8b3627445208a450f3e1a5a04dc05d05e630f40ee8b610206098202ece1501ba03d402e81ed029a02e417986570eee06ec145865701ba0bcc02e82a520821ddc0a681bb04da0e4c04d80b9089a087c34481f1036a0b9c174832d0c9217741cb8272865b038415286570b6a193a173d041036a07c40f780b9180e1b6c725841f094a1eb401d8d0c84db0bcc02e8777029a03740dd81ed01ea02e432b826d051706f41618d59065909b606e82f300ba05340dd90410eee1914379843717ee0e5c321809b01721134344826d051609ce414875684db190c322826d0db50376179805d029a026c1b48d6703ba077c0e883d901ba09cc0fc82e70c922dac48742e783423494152836d0a56163c671841c84e70bcc02e814d01ba06846928d6701360da40f6904103ba074405c82a504e60b9c29583350a622b24175c75f0d2906866b381dd03a20a9405c82eb05d207c420f40dd85e601746b381df029a026c1b481ed20823a440ee81d118d202e432286430cb20ea41e88d250a562ba456485310d2a0bf419d8fcf034224a41d780dc87a31a24172842f0ead0ea6344841f06222bba1b4cd670172127c39385d9098638a420b83b5033a162c70c8d25022e33ea163c64305d6045c317409b9c2a026a145c20d0f560b92139c90f091e0d0204dc1ed04e62e34287809b07a2067c14580f513520fd45f984b513be27c41f08984851702e413982f300ba41040f6809b07a231a46b38689037a3a441458b350a1e30241ff409b84e60bcc15281df1e8e0b243449015013509ce0a682f300ba0b1c0ddc103020a1c9c13981ba858f0174279409b8b4e190c04d41a19fae25320cfc3a90e45053670a814d017207b402e90410eee067c16380f5034206f419681dd03a20da441f432d932212cc3f3870483430684179805d089a1a240cf90410eee0534163905b13521cb45fb85070c86087c6ab83d71051068602e80b903da41043bb819f058e03d44f08ac902fa2d5c7dd85f71ea621fa0a6c2f30ec20b1c0a681bd033e0bcc02e90410eee02e40f6828b0bc230242f081ed20820b0c0e883d101720a944d481a10a1e2b2419681b503f2141c2008ff713263e1c4ce432d8bc20bac172864318b2141a0a6c05d20820b1c07a819f0eee07b405c844d029a004c01d8e1506590e5654b8616865b1a241f983d10a1e2b243af83951aae17d4200832c872b0e544f0414d9c2a0bcc02e819f058e05342268689208202e4287905b1352042439680e10a0e190c7fb821f180e07c40348fbf101d141e5d082aa829b0174163814d20821b5407a819f0eee07b405c8aeb072b143c13386ec859b166c17e42c7833e0bcc3bb8d671c2a06f40f6829a851727b438287e71321067e179805d208202e415281ed0cae067c14580f50daa040c08282930b6e0e5432c866b058e2f5c2a9819d198e26fc0c88af916121a5459c833b00fe247a145c19f05e601748208777054a07b405c8c691ace1a240e881dd1c2a141c2b6896d076a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae0f58a3b143626da0e7c1cf21210e866a08e2b206a3ffc4c1817b028d0e760d28a48872f27144e5891f1096408c4e44395893e33ea18cc34f1116277441e831901690e4e4e189bc808f011c0f243918bca114c383842500f6146461c815e817302e4755438b9232083406a803b09850e0e0ca8b7886db14b4186436980420abc0f78cdc86c731e463583b686bb140402e83bf18f20edc59b903086b3035c48042f1967a2cec5a18b4116960d6430d82f086b3032c0618aac86ab10c45a342e18caa0c9c4aa408b84ea0922044c5e506560874822808b01120b8403982b309da39ac1aa8105085a176a189c29d037a0422161c495097d0aae6e68087886240dc3c18649010d0a4e24f8ab883db1404155401180ba2a5400881ed18521f3c47441ed9852216a0dbc6490525053621282130bb905264ee866f020a1a7c65f854b12dd004602e8011029205340c7c67b1516063c6b0414d985223420a4c05d00222a2c0a4814d1ac2040433b865f137505364678ae311a1052640e81b7109104263fa8c710b85004602e814915160e8c05f8313152a19cc1d5801103da358407a90b30e660da40a680f9021107b605f8313152a19cc54583ab00220e8c0a4836903da0aa679d867a83db19545b683530cde0ab44ee86a30a02152c3d18cbf0ae63da408280d3083505261ae873306d20c4c3468a8b07460b0c1b182a9055a0d4c6ff866f13ba1f240a48cbf0cf607b40118dbf1d250c4e1b4836d06b20534189436987060da45458d6107460ebc07a8eff1ac2005c07c8a1510a50e0e1b48a8b1ac20e8c07a8eff06db2a2c1d78c7f14aa19da1b4c35906ba2a2c33b867b0746135c6ba878515bd0d8e3848d6086bb2a2c33b83af0cbe235a1accc7f16ee19da196c2131f8906060c0874a817f02fc54a832d140619ea196c32d0da60cb4128867b09fa02fc1ac8733002e22aa1acc67b017e017479d432d98fe19ec05f88ba85970cbc14685e7049d077e0e2907c832715dc2fb85b2817f2a5405f8193069e19bc6f182c1141a19da0c9c0bf169e2a5476a8c7f10da312c37f40bf98fa0bdc5a781df03260d3c3378de313ba2a8444585f5058202fc28083190596003400d810707a6193471443198c262a8205fca95017d0b0617b81f321023f0465740bf80ae33845ec867b080602fa0c9c2c1051a064a160c1df169e0a6c160831398fe1ccc40c8c550dfd0b0617b8501012631fc43d88f1058213ac580429b98fe0a6c33d41df969e2a540ef8251062619ea0efcb4f03be0a3410a8c7f17e2242c33a41df863231fc47181df11a90c8e14a828914ee02d218cc73318fe358444c810110310c4e44a89db0e6624fa00cc02300310c3625f837d163a12f2161c5930585067e158819e85eb19241ce42e18b1e0b8200ac4a10029020e036808285e72df421f42f1871610aa135c26b1d0d021e04387670e890bbe15788c685cf05bc3cb42cd8f2e043c4cc414d843a275c02289ad001e004c6b782cd0c9605346b142cda06e346c21c42c98caa3ec2049cdd920b21b540498d6f16250b1e2fb8dd085870ebc1d589868583209c03f88d4855735d462b42618ca6160456683bd055609841e742ab8e4e127c42042a98ce6114433d40bf8cee18744934085817e0212153c545086a3532152c11d16b90a6e2758942852714842eb419385ee064c236428f864e0d1c7438383032a2dfc25f837d1ca90a2e7e08caf05c909ce1a7866f117d09963008778849b0cac10e824c84c3086c37e8cdf0c1a10e2022c9d7008a4112114c4311c56171c1844223884a087e2fa873883db15346ff41df9b8e13dc318867483bb139478241d7884a3a020e8c7790e72088c0598df4833f19bc0cf41038c0e040a0d0c60b0ef1067e1ad811705dd06062c7860108ea33da0a6c31d0291042640a8c971021041630986110169040e3368de70d4216ec0c083ee81bb272c06e89c081d3084c2128cde8137026c3b140e7913a01fc4e240dd89b2271205cc0e119b9017602e8671054a0bcc0f986571119017617a80b900ba171406e40b981ba03a40f683291e8e410422681dd037a0bcc63482a700ba02e45ea80f5021218cc0738323063e3ffc109833514e605341178c85129d03a6194844d03ba0bcc153866f06a63c5c13080e905d1037608180dd033e041405c904105e601740f6907910ce03d42f582491de2320422d84d70581041602e80dd033e0bcc82083131acd040e0cf904101ba01745ad82f301720684081810507f207441c841a180ba03740cf82a505e641046b381d103ba15b40eb84311ffe0aac0d08d252035075e0cf82f31ace07440ee805d208203742f580b9054a0fe400d86270c06068436f81170ed906967f489b8834307d412440dd80ba02e40cf904103da03740d080f520f2075c3868b571c4217dc2608f531781068602e85e505e6410405c8103020a0a4c0d283f903a22fd206ec2f32082017406e855101ba07b41798d6703be06f414d40dd833e0bcc6b381dd03a201742f290410ada0a2c1df80dd1ffe09946928643034103760cf82f31ace074402e85e503ba41041458a9303be0efc1d1856d097e06f415281ed01721444132864301ba0b1c0f881b503ea08a41ca85db085a113c10f4229822e31b40fb421f86ba156c1668228833f067c02e81bb8bd634220cfd04105e6) (q (ReplayFast.packedGroup 6 0x25fa01dc55317ae08ac2004019852e0bdc6608c47202e0062015c67f05ee0d5c00582f7005600e6743831b107500ae00582f700560ddc01c402b80160a340da802b005b0bdc5ce8ab3024e2d22015c289052e0bdc6608c47199e00661578c2d1fee0bdc6c5801880170bdc005820e802719141e6400b801619fc17b82dd00560bdc009802d001500e616e8e188027002c16f82db03de001417b83710caa311c7b4804d042238bc20e400b85ee083c17b80050cfe002c009802b8a1a042c0924013800a004c19782f72006345a009c2f7001640ec0f7845b0421002e17b83850cfe0fec39e901702e204640768cfb0aa6002c228850d17be2f445e38aaf17022d140b688f30186095c036802b01fa1afc4f184690811002e17b873d070a05c408c80ed19f6008c007901703e207bc1af84c3077e08440f282250396154c6238abf0872185c5798bd317922acc5ee8b8317c62f9c12c804f02d22c52002c2f7000a19bc1a78de31116015c14582c107ee002c0fe8a0680170bdc002866f069e378c160888b07ee015c18c838502ea066c503400585ee00141a6800b03e600ec01c829500d2003c0098119203a3fea01cc03b000a0bdc00583470aa200e40f9834d00863aac20382f71f42018c1eb84431001010e17b87b70ce20da408c800f03ca085201dc00505ee002c3388551007207cc1a6803b0662010c80e856f08ee3332021c2f7001600e43db81f3000a0d3401d836f0232003c38b80d480770bdc7e44039801607cc002855105ee065c1bb8fa0801700141a6855105ee002c0288039052a01a45ce800f0076046448b8b488073014402182f7070e3c4c01c8fa1176a082405085c706220fdc5f38bbd1baa29ec0d4405180860d1c1a682f7041e0cc422e8bb5041a2acc5ce80531b3603045de806f1986096c36586c302c605845b8873d1705010e17b87b7068e0d2c1af82dd036a010c01c81fd03f20bac0288eb509f901465828b9d177a0c5c5e48b711762094c02881630e29010e17b802d85ba0482005c0050aa20bdc0cb83771f4200142a881970cfe0bdc0168039158e1c04034803f00260fd400584c51605002e16e837705ee15a45e48bb1160a08b4005402d800a0bdc33f837706e207bc0168be1171a084402181d9167e0db2016c00505ba0b7c16d83770aa219fc17b8569156e37dc1088be3140e2dc45ec81bd099e26346f08992800b154400285730aa20bdc0ca802d0ce207cc8408fc1023100b62a88195000a20f433f82f7005a1c04034800f023240ec25f8b02805b15440ca800505ee2d6433f820706f62f845c68bd306fe00b474382e116fe0c32016c33108ba15ac01684c902d22e0a103c2f716b20d0417282070232008400781e486830bdc0f7804397c22e3410881e51c5e2e12002c5510cfe00140218671058215ba021c2f7070a0a2414b83811076143c5ac883d173a0c5c021803d03fa0d041c5404385ee2f4c144835f00860b941068bb50e7a31445c186e117790c5e22e83f70c2e2f642358be68087059401640058cfe143c32a8551107a0bdc0ca8569062e010c33881f3000a420218bc70100d20a0400784fa808715440ca82f716b2010c198837b08ba2f4c5f1816d06fe00b474382e1062d0dfe172820d018b1c5c08c402d9566013c5ee80c5036a07d45de8bb100de09746c3802d0d6a409c8098bd91f46102a021c55105ee2d6441e835f06fe0c9c5e98bc91f4208445f18bdd1566095c06181b5008605b4231804f177a37540378c8c8aa319fc05585110a9b0bdc5f042f19a4e0bc22a1c0f30cb514f646e8244864714cc5d242a78b4a123c0e985830bc60a9c3ab80e30646027c7d045218a021d8c72183d30ab5142e3aa8fc30a8513f63cd856e89f71cfc81d84c289e7204c408854110310b1e423886f10e221cc163884a89d7368c27542bd8b4a19fc67c8a95074606f415e84039d0e0d1c193873d17150af654182bd149a100a275d08f0bde0f044d844c78ca6178c6f544c1874611ba057c48f0bde0f2477682e10632160c2d480e306b6078405782ed035911be0de85a886b71d5c52980e284cb194c33786011586099434f873906b60d4c599846f14bd010e0218ebe896b13847864201893208047ad85188967160c77d44918b022ac47fd448f8ce207cc1c78cf8802b00542638a9d0d9911d62c18e2a88b707947178ece847b08f4691444f8b36165c2bb8522889b124420e40b98ce202e221fcd0f05c910d6099832b1e2d10ce2f086050c4d10be10e8e7c885727c4080886e883f225c080881688370efc65b439991b20e6220cc0f9102d100620088a8880720946e988ee8803205c45a887f105e227218bc2a7062d0af647082bd12410ffe4f5818910a90fe646c83f487e723645be43ef8ef612fa1ecc8ad0312205a173cbd705cd00661a680b1015e017430b80190bce0a345bc817120763fdc2eb85bf004b10e446c84c2803302c40578617069a01740128689070205c481d82e51fee07bc0da8a7f0032177a012c617037210e4012858f01c50bae344838685cf0bac51f8873143a139463a42af8dd20b9a0e7c2af039d0f5e0cb8b1287a71794184c0a1085a0c221e8c501079f0edc0248362879b192432687f6877b3c244448762877307cc338800f00ca0f1466e820d0c9a3b3a1d6c2ad0fe90ea647f84f111c1) (ReplayFast.packedGroup 6 0x3400d8b0f020e001c04c8c7d008502661978dde8087036c0518b0f001a017400d8107000e01e403b801d06960d3c17b81e501c61794008810f1a02177c32480990d0638a409180430fe5026603c80770bbe003400d8107161e007c04c83d50aae1c84178410f814e085430b40e3814e01e403b8ce70371001e039800d00ee007403a834f05ee01741468a6703ca001c70f871e81470bdc5ac82f700ba036c0008075003a01dc006801b00f2028c58781e502323fdc13780110cfe410c3ba40e1883e21e206dc2ad1ae2036602e800081ab19dc32f80ae818b308433b40c38a8202ba043c58315a2194c1958087043a1b8c81b8b9109da0acc5698d63063a30943d240c19c2a04b2022c5f10b0608742d4824d206a011205fc4f1213102e66cb89b2815f02e40578017131d02f617d8e84815f02bc02b899518fe02e670a8992815f017446186710b02194c0f98ffb0b820e3c6838f07055a06f46458912813f0d4c3504099801a0262024c5010caa0efc63c8573076e2554383864d0ad6390c0248d2d0666033c120823f0a5a0bd413890aa812719dc63f8092813726e44a5833b1235024e32e89b4811f0cac10e8ce8811b078c0ea80268103190c32581fb1fed019e159832480c701e42f483db0c4e32b423885cf1c46168c6fa804b00c614941ac856e80c7152429581d3121d016e2f48d0880a7015403884670d85014620a8dda809f3c04545404787b222b46c788a880873784227403d8c720cb46e0403b9d5208ba01cc501076d00b613e82348057341c56c40298ad234742954015873e10e2005cb2d152204745af400185ee0014000803b001600542d28029021600b2014c2f70579005633e82f70cfe0d5a005c2f7000200ec002867f00163ff42478a6305ee00147d98001007633242478a95002a00f404f85c71b321de200ac2f700020014664803b0aa23ecc2478a95176a07841078ab31b362ef46618c950d6600540498b05005200ac0d683f9181900ae329859f0102340c5ce40158ca617bc77d840d2065002e0028ffd05ee00143298001002600ec005867f00563ecc00a8cc9071600f456382a7162500ae2878b8d021600aa005c67f0a2202ac7fe867f05ee00e4005403b8cde0d3c1458de2807321442c183a0802b0bdc00286530002004c664867f002a0c647d9820f041a0a5c14a828903c2123c04680af058e00ec32980130986167c01c403b8b06178c071876f01b100e62068d0305ca1cf40034001800a00040fc8a948003001400080390cfa042a01cc00102160bdc002867f03e609b47d984c7036a0c6400081f1152a07d401c803b062d00e6559804f177a0d7c1c18bc905da043c1298b711706059c01c8c9b024100ee2f48f131a2d005633f82f70a2202ac00a8ffd001707ac5ed4001800a0bdc0008a0500162d2417b81f10e1213ac54a81f5080636647488dd480572a0c5a2400b800a19f4000c67f0002143c5c6854c80030bdc00281ef0056002c16d82df0422078429684e7000100ae0fa8a9480170bdc00285511f66131c0f98fe5063207bc801821103c214b40008801097e16740d982e307b60d6a002c0050016042c17b83190cfe00ac016cb4918fe215a015ca831691001617b800b000a1954280802b005a004c1be8107004203841728f0906ee08241648046805b0bdc002800b0a0200ac1af802d00ca07f40fc8363051e023c16581b5017a2f245d88217177900b6005800503e6140404d402b9c5242cc32284a3078a0da45b7400b85ee19fc1ab80050016019417b802d0cde0d3c1b48b6f00560ac407082e8805b0014005806505ee00b41f681f3100202e4015402d800a002c03282f7005600b414681fd1992313c1728377069a080c083810f19e600841ca8c590aa62f8c5c18b05173a387c0a984f280732f2437a8dd50d8a2c12016c02d05ee0014005867f0caa00ac378834d05da407419a8cc900ca041c08780e5072a196433b82e6805b0bdc002800b0056195403281ef03e207e4296802d05b60b7c3278067069a02d41a3867f0caa0bdc623810f05d60e5401c832f048e093c2ea841a80731ac45998309002200ea016c2f7070a405c801806503de14b40f888d90dd2311c095852b005a072c30b8be317ce2f245ee861b058900b674382f71fee07bc0da802d1d46141a016ce8705ee3fdc1ad402b8caa019400c81ef00260fba00cc52d08f20002005c67f05ee002c3378273069e378c160801908a2143402d8b4510463794541401985ee19bc6f1888b003225d4198817f0241006617b866f069e378c128888b070a30d40d882108017001433f82f7001619c40f98fc906d20a34106804703ca0ee4016400b8cfe0bdc005828d003200ac228850d155e00b401c834d06ee0bb406d8b988073016c21f402d88a214345578cc906be2d140168377141500b65d982e517a21cf45c086e1024e2ee45cc8fdd02e21c62015c2f70032002c32a8013005600b41a682ed06ee0bdc090402d85ee0b9407082f70e1d00ae14682f700560d341b78377041a031470c402b851a0bdc172802b02e200b2015c11909860084717820c803319fc17b83570016006417b8038803300ac00581f5051a00140da8295051a19fc17b8c8700320d340214019852a0a34643867f003211b417b8b9d1c3e0f62021c331021e268c01d80bf077e))) (q (q (ReplayFast.packedGroup 6 0x12ec169854281cb195435086a30b9e15a407284be841f2da403c832f19e242a40ce832b0c8a127c25084a31f4a083c10a821704371d04134421780f214f47448794842b127c7d2864500f2086c2e9852d12f21a841e585690e160e6a107c649065e1a2467890a9040e09245d7821b047e393429642078d1208e41488ace83f3067414081f8811b128c250808d1529063e0c78206841b01740a6420780ba24fc33b8d610cbe13dc07c884c84071b9406741fd81f221aa0fdc2fd0809001602e800483f3034c55d41f5953616620f2c0fd1ce9076e6d781510dc905be854816e8363140c1aa40878f1a021a062c1bd018906661b28c8b04ea06f45f28246808b2c3c022416f82de3062028c0511c69019e32e8066813f19bc04f414d91da241a0a2c60d2059043623d842081ab211443840d18792098205cc22d1a79026e3bc80938426305a01ec33b007900ee04a8e150136024c02580d50076012c5878087137202e42f18583015e12447918229133900ee4dc80b9018233e4068888f007602ba068c5e3161e160c0ed8045049902e62fa8f27017100ee06d894b04fa198c2f185830d260cd401d86910426150454a8edf19be3b244ce81451085024e04d80db1c2a024c0578c29015e269c4dc894b0a7612cc4bb80d103d61e442b240d18bc6160c54a8e230fde211c0de83a3029a223a049c0db055a066415b80af01a2124404989a71372252c6e1898481a3144c26d85830bc6194c54a8cf901a208146298d05021a0b644a4419989b614245f0409b9c2a026c091858c8137066400d80c11296026c7de87ba833317a473382b71ffa0ccc7f740959c2a02520c4c3e1174d0536741814d1d01053e4738c291c2a23fa09fc1c51d65039e146832f194101160d8804481af42a44c440cf819e30a449240cf9c2a24c2023c547215e011c802408581ce217202ccc0b1616021460740479c2a017431288210602151c73b89dd0f0e066402c80d701a6033c02385d30b92089c34586410ca600a4010800f03ca0b42023c5471cee277402c8b0d00ba0c0433786250f0e36cc343833300560e7c2e982450d3604fc4c0864f0a1e129c464844c806714140238501144a00cc0c488648067141402380330a02135c0a741ef837a071482f8a2a829f017447d88a9144a219407c815f00ba23ec2b18f030a62378c4af40338a0a00cc0238a3100ba23ec28084d7029e0efc2f9886501f23a7a0ead00910c9053e5128f811391011e02381d50a0a017428084d7029e158c29981ef11dd053e282804703aa017428084d703de23fa023c1d50066141428084d7008e053c51d88ad028225820a7c5630a66286444e814112ad011e26b85050a0201740ea81f90caa053c07c8c7304d6011a0eac50500ba14040ea88ff031220920eac1d5031200cc282850109ae21c451986bd0e62126c29989710a32212c21283bf1a5a19a20f8c05d0fe600044b141d58a0a140432a86bd10d203e4372826b126100ce282805d0a02135c01981f1144a19bc0ea909912bd07c62828501006607c402e84d703ea07e647f8d8f11dd07d62828501006607c426b81ee83e317b473186bc83df053c07c8c7302b210d4023414f90d2363c42e40479252363c49840338a0a140402e84d720ae1af40a780330666158c2668397008e07bc299895711de24a43a9885c83df23ec43280f91bdd078e7818d3c80671414280805d20ae1af40a784d70065053e47f896110d222b407c814e808f011c44e41e181f221a20eacdb1000106b62c1902082f7160c77941179bba127c6b781ad1ffd044e09382a48187267406189b881f7279c27a899c81e7017446640d19fb6168a04ec2131d39019e33086651439018e2c285a680970f6c148806701ae012c2f486531a06160c4aa8b0f00ba388c7018ecd077610cc068833302e605bc03140678b06012c3298955161e15bc1ed805d0522388c7018ecd052e0a641dd84330eaa05ec068833300c7174c033404b87b6018c58787390c06221c1b987390c0617a42c18a950bba08dc587820303ea366c300805d0226012c34183bd210a135c0858b491506355442b404b8c0617a42c185a10486281c04e85e9161e012c285856a809717a42c185a10096140c7f580fb1691012e54a85e90b0616840258ae7161e143c7fc8d17096e12ec41b82b3062a045c07941d190fe22d419d8884839725a451f818d10e506e65418a50836b14046bb85208367076c02241b18b0640dc0ea81e3056a10dc01341ad808239520d4c85d07c2211a0cdce150335068e24a851e833727ac33b865f13b1031e14280c70dd5065e2ac855282eb2b6c0e84167a02e15ca096c4ef075104ae5548454824b14546fa4121949e1a2a08ec023034635bc21c410f821e0494215811d10de04ac4f8411d90de04944f88121023a2594520805d120a10ac73a83a30a4640c403d812c82c70cd40b0c1331c01049632a8125126a25ec090412b9cea13045514121823a2594458812b04fa291c13a824911620174482811d12ca048443789cf00fe04b60c3815e825704744b287c510dd0496437805d20162412091c0a91915048607c886e823b01743fd8000821f017448240fb821e206c07d88c0821f308c07c883881c7020431440a38a62352a04cc05d0551010e28a855280372c3c06c400780ba0004051805d01b6) (ReplayFast.packedGroup 6 0x4562f78fe6821b0a7419240c78b2600ea056c0ad02d501ae03580c681db01ac08640e580d61192069c06b03d103260358c92817f01ac58a40bb80d63312056c06b0d55027e03586c8812f01ac04b400980d6002204dc06b0d5901de0358282809f194c26b84230bc62c3c39c83c705de24446154049913a28640248a0f009e160c13e8afb152a27140de907d10b9013e035858304fa0d940a081650f9a02bc3118f531f72032423e85f504c6271436087790e7211d435d8213084a27fc60b8231037a02ec6b28d3113bd012650c889d027e217201fc4871eb22a542fa81bd01350046014804f002200fc51880c11d2a199c17c8a230cce25747c280bf13c900fe09c8028802f2894773895e8023005c82b8010802f004402e87df0001004604f80490022034c08a401180ba00440b788c48023017403b801111ea4044072401180ee0044495804b007e005a008cc8b037a004203bc05d00ee22dc399887d0d5e005e00b892c80ef01dc14f866f015a2b0c4fd818080ef034c02e807710ee19dc35790a48093027c0768057037601244f284f70cf5012602e87df009204564fe8c97144503b60dd80c11b46005c516409f8f1a027c06080570096265c64b80ae813f027c54a835301da32fa04fc05d06a6027c63d811506a631ec02e80e50e6605ca04fc8f9114e1ccc514404f813e3ef4014809f02ba034c0278a1f192e27e2027c0d7009e1e346b080f91055013e7aa80d70cf61b9407a804f09c5040e08180db125d040e70a810301ad05760148e15013e035c3c6892f02070a7c0ea409f8052040c0ae809e814f1de41098a95037a08ba04fce1512be029c04f84cb115105760148103014e035c0b9873302ba027c2fa81711ea625620b8ca9501db19bc156835303ee03b40bb832481db194c2e8864f01da08820aec94100ae3d4c2fa86770cba3c9c4cd40a79c2a035c0b880a702ba22a451581c50fce285408740a781ae05c40ae81730e66256405380170b7a289a053c27d0e66034c05341739852226a0aec15d152905c606b816f82de2452081c02901ae3854081805701b6048c48a416f8246015a062c0c5152905760e985e30b06057467c41038036040a0aec54f078205d2081c029020628ac3ed8de30a62218418c908d143d045600b8a268207040c39d87330fc5040e17b866f11be040c4548dc5125d040e6f08733037a185400b88a481cb005c47b40d79c2a017447d80d70cbe239206bc05d1c2a19dc47d40a7943e41a44e3402981ae28d4053899f005235ec4f440d79dd619da069c7c10ced030e1ae8010814f385451a867b09d22802014c02900ba23f2014c75114010066014851100ca0062052c3a31fe102665528313154501be2fa8c9080db234c412807f10f101ae03586770cba1ca450a806b18fe19dc32f87d4808b0114734406b9c2a01bc3c4872f00da01ac0c3815a80e30d247b2406f800e01bc04c867f0fc201c460e87d0813319fc3f6406f8cfe1cbc037805d0ed101be036806b00de1d1c6a287bd02ba0294534406f9cc21ef404c87ed00e201ac82888031a6e1ec4036806f05560c3c3b9409980ba31dc3b480990e6e1dca052c3a300e201ac037875d0fe23a041e487b081330174193872f0ed201b4035851d1a2e35143de40778e660262034c203029d016603b8079014a029c626403b80762332005ca65001500fe2c08102806b106443c4029898a00fc2af4025865e1a240ce900f215200a4012850306560cbc6f6826703623ef45a8402987320fc2012cb1b006a1a240128029065e067467890a908ae27743ca40358d120094014832f033a0cac01a823b158e1d3c2ee80570b1e0fac08a81d90b5d00d6012802900b217d4344832f033a011c195900f044a060c0088157006a2a540348a31187640f463940699ba2015a02cc32f0d1206740238cf10656403c39c8979036e15a4186403591a6272476c891e80531a2419790a919e200946268029047608fc22b801116d2043a014c0250d120cbc67890a90b56185c2ed823f047600a40ab8457002100a60128689065e33c485485ab0c2e176c11f8457004a1a241978cf1215216ac30b85db047e08ec83a8583201e163c324819d0aba0cac1128183061a00442b48d4d0052130c07a870102be035c01a80c300b100a66788fbf074607e470e81fb012900967de820f004a01a421880e516d201e41978cf12152034c12481710051034e197832b1f7e333c040820680d31c040698b6300d100a61978689004a073c03c8029201e0fcc19586550422082c16782d50c9e1754122816f14ba0bcc25e80d701ea135c33d8b1882e31a241978cf12152185c01486cf201e0fcc1958fbf033a06f456381d9100207dc0b8901717fe130c26b83a302e6166c04a41738d12403c5708a6b14fa1014347817314b619d40ab80f9121105ce50b8de5143900a61978cf12152190c10381cf049205cc11d8bae804b1a2419790a9033a0cac807830d004a15a4014879702860b320b9c64702f20b5c16c8173041505e6323820904220b8c0b9c70101a6240417940e5841e2da41978689033a42a4807804700ae0094337832f19e242a40ce832b01ca174c4bc86a10ad21c2c1f540259bea0092072c689201e0fcc197819d008e01e467890a9065619540bc821b042e003c072817307d2035c1f58a070562)) (q (ReplayFast.packedGroup 6 0x2546bd805d077e1794800800107e612ac21d83fb01ea013c26b850109721af40ce8b93171201043d2808f172a016c02f8130811f0efc544405b951a00bc1d986f90d6e01845cb404f80ba0f3a022c56301a100a62658c90804723647f2401787460eac0f6803a8023120c01d400f802e004463f8e15002e004402e80c110ca257c47d818701f23f64497800f030e0d9c0b18f32801f00a4515802300ba23ec432801700221a3401d800f115206d475089e68053008c02e88fb10ca005c008868d0076003c01488a9036a07bc55189e68053005c0118d5d0075008e02e88fb002e0044060895f10ca03e40c38fd9125e1f0c0478159066a05844544017812a3854011801701f2011402d8029009e27240508ef70dca24ba050ca310dca3ee449782750b85013e70a8045005217cc06089ff0046257c0c387e307f602e405080b1215205140278189021d02e670a80450052016c01187e3002e02e4805892e8173170c195821d1cda0a1a014ce15008a00a45158023002e03e472288a8811f37bc4e4405b8046005c07c8aa68053008c00b80f9154e02540608e15008a008c4af8187002e03e4014849313921b94497815f00fe22a42f88d2a808b13fc340800e802f0174007855d1c2a005c47d402981ae01744278e1507f6005407d879913cd008e007855d1c2a219400bc9f709fe19e2007ce150182003c00a895e801f003c00a8a24801f003c011801510ca017447d80c11cce22a400b80f90171008e00a8a2b004624bc00780291152178443282ad085d00a6007801500ba23ec0e288cb0fce043a011c05d0046207c47d818d1fb2011400840239916003c00a8865004628ac0e288a9188a17b4148802900223e2c087813d0ee22722011c00f0046016c014402396ea27fa007c00f1c2a0054518400f811e003c01180c1002205f441840238182003c047883103ba254a007c00f011e008c41580bd16ea216205ec00f011e008c0088e1510ca011627c867a8047063405e80290022123401180451d6e159a022c48d031a01142b340bd831a38547ec892f1e52248a047c00f00ba053c42f80f900d1011627089fe8047123427c8566801f00540078e1510c9003e04a80f301ca00a40608015055a040c022895f0efa220c084833506a2358c0478c25001e008c3d28ab512b5011600a80f302060ab40228a25114219ac090809501e6011400a80e5020622843ec8029055a0cd41a88d63011e309400780230f4a2ad45104045802a03940798103055a02f40b28b73008904261568dff02ee19ac08441659c2a22a205ec18d0052059445488a30cd60d9c19a82fb017a1d6445281e70cc2064a0b2c2ad043a179c73e41219bfe05dc084c2fb05d1040e0608e1512be3c4451240f3818225745118863031a005451880e5058a27f40798f2d007503ce02e88f910c603e4060819d12ba288c0c682c50aa627f459884e5021614145d440e5802a039470a8a3081cb00540728e151449039600a80e50d1a0044246835301e6040c0c6886510263d8462d41038d1a004424681410aca3d4445440f38d1a004424683530656367c079818d0ace159427085310f8e27fa079c2fb10c903960608e1512bd031e04a8cba818319fc00a8102812b005432886550cae2a0c04a86850d0e0482057c01513bd026600a8966812b195432b810a81231c0c04f40578676066201dce150075013e61887250b1218fa01dc01501e6211c805891b0076223c3c6891b009e025401d888f055a015c4a587a70132073c0848985037a07642968f78809f0adc063403b80ae252c02780c1027e025454a80571296013c060813f056e06f401d804f00ae03044a58f11134e09f405780471cee2674298849b057e360428d405780ae223c06688cd01b6246c00d816a80af015c073891a80af0334466884701f22512027c165134a0174466804f0096025402b888f038a0c2c42340578122267402781650656413c4c2849900ba233442380570a62357c56a4057809e012c02b89b902ca3f341d6810f066a319a027c94b02ca0ab44d38847009e17b4217404f81ca013c02b40e5911e252c4d388470122267402e88cd0f4226e429b803b031a071462f8565057e0ae419f833d01fe03dc31c863505420dac2cc869101da03920b2c1651636223a0b2c05d123608940b288cd02d7371404a41658b260592048c0f30122164c15b8b1b02cb013c01d4091908e2c6c44780951d420bfc4c24077819601da00ecf7d0f4500262bf857d01220022006c01d001a3172022c087008905762998d9520e231ba06ec39301b903460f0814e806700cc28640b981720afa062c1bd0925030e00a810e80a3005470a8950809f012c13240158cee19ec32c865f0cba030c02e80d100a223ac474860b009e03147b2804720c213746d1801480a3030c50a8050818b1e8c8308589008e068400a8aed0622359200ac60b0ca61ce439582db002901460688677018a2832027c67b0186182c2c486770cb219cc2f181a102ba136c3888a951b4601440d7804e82bb19ec33e8e4081a3034433b865f0186017432e8a1511d503460c7867a818719ec63f890b00ba31fc06188bb0cf5030e14d8c7f0cee197c478815d113e03445088de1037a030a068c6770cba31fc32f8a170fae19ec26b80d1011a12f20aecc7f0cee197c39980c51421) (ReplayFast.packedGroup 6 0x23c0db8531006e053c023813718c207ea005c05f018204640a781b703f6002c2988d11025a0004153400b8062030408c800b001e125408381b1025a3682005c02f0015030600c802f036a0464023805f036e07ec24d90830a62352c19a84ac806310ec00c802f00be00c40a7804713ba052a018c02f036a006409c814d023204cc112821b036e1f940c68d330062098c77380c1067209fc35c847f0aca14e40fd403b882200ea15ec3df00750ad61fe803a8563121401d42af874a00ea155c4e900750aa61f0803a854f138401d42a58a2a12a20a5c5150295003e295800e853714bc00742998862003a145c437001d050e0a1800e83db151400741b3894a003a076c4a7001d02fe09c81ec810f0ec40764037831a1d32017c019005e12242f3832b0366030c0588e1d1a2e08ea017c21d003204e424480c3010e022465180b0803302fc0a68037017e053467281b702c206d419d802f0bea17b400c836504ea25aa12fc1191ba607ea05fc0bf00de00be01981b50bce0584017825e817f05847de80b1044a086c06186610aee17dc64c85b31c42320c05f861e84bf06dc19d86930cc607ea05fc25f02da0a2c05f42979e4607ea149c5810ce2040a148c14f052214ec0fd4291829a053c71080c30b121a34148800f093e0e82148c00105210a361468293001e2dec0fd812d0f3a06c2149c14d029e0a4c148c29100750a4e0618293052b429c05842938002179470e83a3036212640a78c2703f50a3611285bc84031794146800f0a6e13c4100428d851a030c75d81fa851b0a347c74291891a15840fd428f890e07ba00bc139002d0a362fa828c80e3182c038428d8eb607ea145c33506760eb40da40338bce00ca049c1c51ea617d40498a6e8513017408c428780ba0582142cd2901850a0e02b813c850306ec0c6819e84f307bc812889084e70eac01d4271835e09b63a8812a825304a4061426b83de07144484269890200ea133c2b902c109960cd805118be044a131c367036d0986795803a84b703c405842598a82396c7ae8c60802b005454240b1802a02c2005c0150015094e00a8a3c8083005402040d1802a0342036c01500d9093e00a8fd0806b005401a4049802a0122042c0150109093600a86bc837300540dc41d1802a0742070c01501c106a600a81a8839700540e54247802a0e72122c0151f39090e00a8418848300541ff423f802a2b2a11dc0151555069600a81a483d700540f54191802a064206ac01501a908e600a87b4846f00545414157802a055a116c01514e108ae00a903c845300544064227802a32e2110c0151ddd087600a876a843700543b24217802a1cc210ac0150e85084600a87e8841f00543e6420b802a1efa104c0150ffd081e00a878a840b00544034203802a28620ffc015125107f600a8a0883f7005447741f9802a24320fbc01512c107c600a89c083df005446941e9802a27120f3c0151299078600a89d283b300544e541d5802a212a0e9c01510d1073600a88708377005440b41b7802a22f20dac015117106c600a88e0835f005444b41ab802a22ca0d0c0151159067e00a88848327005445a418f802a1d220c4c0151475060600a896882ff0054525417d802a27520bcc015127105de00a8a1c82eb005451f4173802a27d20b8c015123d05be00a887e82d7005449b4165802a24820b1c0150ee9058600a8908828b005441a413d802a20b2098c01510e504ae00a889c8243005443c4119802a209208bc01510b9044e00a8854821f00543dc40638bde0eec031410989a6041e24f800e82070ab400940fb8526003a01cc0131a3640dc7d2832b206e087401c40f39ade003a072c529001d035e3cb800e818309e43f540b1816207c205ec4b5007502c64358187016202f443581fd06ce0cd40ac815f02663c0c70088ae817b24cc435805d2016240a05cc5f3003102c602e8902815b00544f940959c2a00544ab4047808e003a015c0950055028604a87a4809b0254026408f812a3ec2032c09512a9018604a8a8680bf02543d9405b812a2b12027c0951ab1011604a8840807302540e64037812a3bda019c0951a5500be04a8c48803302543454013812a193a005c14f104a22e481188ee8003005402e83bf07a2045c0058d7b0bca01741df900100021af40ce8bad17ae00cc027400b8016004c1df8019084635ec01985528033154c02e83bf00ca04ac0ff8107085a067c2aa400b80ba0efc2f29001000235ec262803909ae067435e800b011e28542a98bd7008a2cc2005cd7b0bca004c00c83bf0986128c324805d2002000401c86bd033a003c752800b151e2ca408980d1008204640bf832280330efc261864d0072400410281ff00322e2485586b0801735ec08783bf098a130c2518645092a01742f29001000200e435e8013033a135c00784ab07f6002c0688d8f0081002e59380370876298401783b30df21adc030800a806f003c16982d502321cf40bf803716622c7c58b8b250a2e2f5c7778b2b0d4e1bbc2e98b20806f0e2402a80d1006e0104299866518c22e7c5c780df04be02b42d681ab0c79010647780f910b9004e04a800f00ba0efc2f29001000235ec255843b07f6010401c84c30d7a067432284a300262e4c591836903e6034401b8019011e38645ca811902fe0ecc5cd86f70a6a14cc37d83e68083)))) (q (q (ReplayFast.packedGroup 6 0x25e00e8047005604e40f0889103b20bc40ea401d812e017408c809d012e00ac17581bb03aa007419080c3204a02c410b868d028a09f46c8829103a60b7c54a85a5037a044c60b82bf0da208ba00ec071003a051204ec0970272073204bc02b05d604e406d8353016e08240d581e10406026424d8d4b0a62027413d82770a3604d428c8427012d02761758353027202dc6a585310056080c24d81ab03c20ab428d809d191102de1758b6d06a6036c015815113ba32fc6a5853102a6067c44882150256126c28c851b020a109c09a80b7142a030c2fd80978d1a025c65a83450f85054e0a980db00ba06dc0f782ef03f5054e17583531a9614c415680db030a07a40f38c6102660c940a0821302a6350a0c2c2eb06a6352c29882ad01b601fc0c2809518c204cc1928213029208ca0c2c27d027e0b5c83e415182a20bac1a980db00ba00ac09c81d903ee06840a7821103fa01fc13e849b04620d9483e8213034e09740e18af11d920b8c099818505d9054606d802b027215740ef803705e608e4173827d03ce02540748973195602c40a88e4485cf067c44882e7025508e62ae823904590bce0158139003508e6243827d03cd077e06d855d005604e411c81df090e0bc411641df8056036c2ae823903be02144b98153195508e609c809904720daa0efc0db005600dc31085f503be2244178cf1103cd077e02e8139088e1094168873912e602c40ef8280806f04e402e814d006e07ba177c49b00ba04e40a6827d0116322429882130a32109466f87930162030c70e843d183d0bb60c584290a3d036e06d82eb805604e402e816b02e206d40b782eb019e04f4074825a85d701740da8171005605bc09c816b000e07e40a081ff03060b7c78482e58ea2059216fc27d0022188a152c18d027905260de81c505a90236099853101ad00e609c805d049a08ac0208f8301a100ae3c682a502e204e40b581ff0056033c2728970805700e402e81630bce345c0ab802b0162160c5668023011a0b92015c17100ba06d407c805d036a058c3378149142a0aec061829d1c3a00ac1d182730a020d0a01cc17100ba06d4152866f02ca126405280391d8202c2152cfbd04a202c43c6817103f2011c09c80cf02d60a94164ca1501850a9616482a502c90b260838e1d074612f426b8d4e854b3dd40ff428d80ba0062137c29908a5078e0e6809903c60622131c5a9016108060f8810103a9068e1398e1c819b060413e81928107017416f401b8036078415b81ab039a08e403f822b02bd006e00d82c903563714058406180b607bc0a68121043609f450a80c3052241cc70e87e71ea6188c2fd814f03620e8c13983a7076210f40df85f90916011c6dd80830345016e090830300c20a3400381b706060184090828d008e07ec24d805a80c30534090816100c21b640db406182c20534003814f019a08040d8405b82420c0c146804700b614c4841811880b705341318f5280430484181828d004214c433786a3066a0182010c02101863c6c0908303051a008406185ef008e089c85182ec80430484181828d05d6011c113866f0bde0c0c55e858305da1094137805b00420a92176c519008d0bae0908303051a011c00081fb0936199415482ab09a10ba605883a319f100de0db8119011614c401b40e9952a06f478580e91d050b9e2998036814b04f408081648073160c15d82bf053a06f401c85a9014a059209dc22702750b96337880100250a3e147814e845f34c4074822e85c707dc0a0818885c305840a781fb025a39ba16fcf9302990a4613e9068851f0a3c0a640cd80020334148816085a30b4404a42dd9d1e0daa16dc05d036d0b6602e81fa85af06f416aca9501610b4e02e8120851717d42fb8425050906ce0d9828b05350b4602481fa859f07dc60e8094859b05fc2438174858716240c48203058610942eb90a10bea1d6c0bf42cb9b720362164c0db02d50b1e0a6801103dd0b160f780f903a90b0e0c48c1d04050b06160844504d50b060fa81ef047704846c181188443402c0bc421d820e12fa0dcc22102ea14cc0bb419583de03c4448414b8a760a9c68840b583de012c0588017047501960b086631cb603043494061811606dc007814b0ade0654509821d18fa05340dc8de302c217941e9806500c202d41bc8ab51786183c06141b986e201920a5c1ef00da052c3b1856f20b206e40088c7d029906e6583837515fd052e036814b20b206e20a5c1b10ae2135c11b8c6f03f5023e08380e4811704640c3808b011e0532045c00f011601b408c813902c2052c0ad836702660cd419d81b5055a0c7c4d5836a8297061c08c408b805e052c0a6856f0306022c1b542638bea3df4352414b801e04840178d47028103060b0814d0bea17dc06182992055023e0078141024100be08c814f031a00bc04787e501ea34cc03d80c1041a04e40b0814b0a6e1ff46d6851b09ae0b0c0d8414b8bd60a6422b40c1829e04640078f110241023e08c814f001e048476b81ee805f04cc00781210232053c0c6802f036a023c0a0814c811f04640c682ad18be0dac19a82751e260c7a018ce1d018500be08c814f031a003c090802f1fb20582017c303029e063409c828d029a07bc806827d19120c1c76b400f811e06dc00c8119001e352c19a87c2801f006409c814d001607bc08c802f036a) (q (ReplayFast.packedGroup 6 0x86004801d000203aa006c01d0272017400280210369001e004801d000203ac02e801d0162030c2bb800703f61f9c07881bd011204aa003c009003a0004154866506a632fc2fa85b0800b001c00e805f000a01c42de4007800e003202dc10700cd016613080850895003602c85e700b2001417b805d1922172c06c8073001a387c0c74059800a002402d810700b2019e04785cd032d016e17b81b900862f8a022c107008a01d45b380d6809b05f40f4826103b1007e0838f78800b001c004801f0cfa02c4000801d00ba0014672804d02c2064c0e28c8b134a05e2026c005009a007c6b585f50012000400e80c300ce1a4429881b9011e016603c80d8800b002400f80010cfa013400e805900090136004801f0cfa02c4000801d00ba179c026816101e2064a026c009003e000433e80b10bc2179c061805d009a06ac812814c809b017464c828f204a08b200fc01f01860fd402d85e50bc2001c00e804c80b70b2c02d409d8532023a02dc01f07ea31f400e80c3000e013628880ab03d6300412382a9009a080a00fc01f01b1011e1548d12805705dc0be825302ea0b3427285668027068429d812a801300ac00980470c32002402e809d003a016c19081b4813b002402e8007002605840fd8663008e18640d8814f025a14ec78781190d220a3c0ae80c08057004c015828c812f17d42fb82848057002402f801c8027025c00480e704e2052404b802b0026011c0048f7b033602bc0b98ebb0e6a030a04bc09d0026033c0b280a5012d01362fb804c80a3033c2438170808f002463e81cd015a374c1014015848a322a009c0070011003e02e8244801302dc004820d001e02dc004823f0dca00cc0b5400f816e00240e6820d035624ec04c40098012004c0cf800f028a014473d8ea115460e8c23780b08027003c15b800904521b9401981f88013004c0078f7b0011004e004800f037a004c05480b1038a09b2009c013001e00cc2f380150262055c1414015801e00cc004801502022a946e48e750c7605c41d18ec104c5005600780090202179c55287991cea005431d84d707460e44137401580660adc7bf8014802700ac0074009802606f4004800f022600cc0d7813f05a9004e007830b022500260078113056e0594063817301c209f40d781cf003a179433786e501fe03dc645829f0416043c50a80af018619940048227093a011c009819b0162099419a836101a6375c36b40098c7a1fe400440e186ca3b9c19a819b1a9604ec023400f85120b6c02e800f0f52048206ec27f03160daa063c051022631140d840618292322a010c05d00c2008405840b78272017407080b7018e053c08c818d05c1031e07080b7018e04e40f281730336044c057818d0cc614ec16e8690816f038402e813901ba05cc0d880e5035e00cc05b816481cb037402e81b1009602c40638e2681bb017406e825e81c301740db805101bb0794063c05d018e06dc02887510129034609c8161036a0cec1b282751e61031e58d80c701ba0e8c02e80d11efe0464045818d0a6213c42b140dd818e012c05883af1636017411b80dd009602c43cc82bf09ae251c13540dd83de046412480db830e38ea068c05d029e074c0d08ea1154602c40de8f44818f2c6c02e81af022624ec0d840b7988a044a04bcd7d03fd018e0ab819880730a9406740379196030a013c3a304dd004e2c18ad1053200dc39c85dd0072009c07680ef0286039400981470cde260a01cc3bb047a018a01bc1b3053603b40134015802a01a2015c037000e017411b802b003a00e40638117012a2474095403980ba08dc01580390dca059201ccbcf03fd00de01b80fd08a21e6201bc0af00571d4401b850d005619bc02e819b046e042c12081130dca2cbc63a81651d4e067201bc00700ba08dc015803718de044c028893b035d00de00e80c70dca0b92015cb8d09be007401586e502ca031c0d782bf038a0a52015c05d046d0076015855d006e00e4228801c807300ac01b809700ba00e40f781b109e2003c08c849709623dd407080e90161007601b80d1022600ac04b801d0aba00e405b866f1b963e0429886a3066a076a068c02b0aba00dc01c80b709b2125c2578f7505d102de0f880dd040231ba01cc01d00ba00dc05781fb1b92045a01bc02b0272017401c81fb03d2080c08b8037010a04ac69b842501d202c43ae902504261e4c061403784a200da059c133084a0a6a01cc02b0aba04e402e84e500720a3c72c8118807302cc02e801d005613942ae8303027200e407a822b090e25c46e58f81043a03cc29881270236144420b80d71a4a29e201cc6e5003900de01580b30aba007401b80390dc902ce02e81ef003a0b14372409d853e017411b82ba806f00dc01540978272017400e814d04561b92030c13900ba01840db404d83d61872015c02b00ba003c015801d009a402c0ab402b805602740038096813b0174003814e80570174015814f003a0c0c02e8139036e018404e80b0805700ac04bc1a1012e02c481282c8813b178c2c18047152a33e42a781250166152c30889790add00ae015809782460072015c01d00ba02c450a80c3204a09e470e86e520e60e8c13980f5216606ba00ec2eb06420174015801d008e025c0a781a103a607dc068891c812f0074023824d027200ac02e82d1012e139401b8f810035) (ReplayFast.packedGroup 6 0x1ac034819302960682034c05d00d101ae078812a805f001c019802f00d602240438131067604f2044c177067607fa043c007006601ac0178009004a00d4000808702ea408c0bc40878676052c067406b801200940038035037200040058005012a06043898d14805f0014003803300ba009c01a802500ee0d9c01781cb007241fc08b403580ba002400380350066009c08380b100d63e4c0c9406b801200d40198027020e009400080b100ce01ac0438f930255021e1538e6e80d702c40048025020e001401a8033004e019c7c9828080cf00247c981a0806b0024083802500020a6404e829b0a221322017c36700ae00e2012c02f00ce0092017c02f0069019e0038067006a00cc2f9806b010b001c0198077044a01e402a80dd010e126c0428519210610940bc80971e45021e0bb8c4503fd02160b680b1000e3e240e0853f0a8208140bc8dfd066e2d9203cc007006601dc02a805702f2396c0ff40258012009404e4077800e001404a8145030220bc0fc406b800a0352012c0250ae614c400380350066002c00484d700ba2cfc00c815701f21b9415d8e2d03fd009601a8009167e0004012406784aa00d602e8007006a01a40c9403580d204ac0348005033e009c0dd8035212a05bc0c380090002002c05882ab00d6030c2bb843b00ce0afc19e815f0f021b741b5406b855a00242c48671020607cc084406984b6009e2f28005001200040058007016205840db808b03f614c41558bcb1b4e009c2ca402f800e0a32014c0371915007e05887e70185002e00f8b1b000e007c019800b0052017400c8055201605e40b581ff0cc600bc3498ab500dd00be05880dd15e2002419a833d067e00bc0f9818701f2077415d82bf0a4e01a40ac829d03922bdc0998a751cbe035c08381ed195e32c4714811d0535015e0ed836680ab00cc0988157027a179c02b4029800a001c019814503f2402c146401f8162001400f802900a6017407881b680a70174058804101e20462020c187028224ec0a64029800a001c00f8029066a02c4004819f03a204ac0c981ab03760cf419f82ad01ba01740908af1005e07cc53a80350222061c0ee82bf0a4e04bc0d081c915ee135c0b38e5f043900be02a80c307ca0f8c020401f8052002c00280b100f200bc0cf833d067e017400281bb1122067c30c805502422bc400f81c100a61f14448805500d6112c1608467081d01ae02a846100ed014e0028009002e004c0d08281010e159200fc005001204ac0fa801f002e397c0d0843d050225ca017c0790052002c0588009005e045c0ea805d0232071400f82b91c4e397c2a082a30542110471b82190eb900be017800b016201740ca402f80f200a400280550162002403f80530746005c017844708c201ac0ad815f02d203d40798e5f059e1b1c19e836b04f60242017c0b1000a01e40048053002e0e8c03f843d00d6056c0af80f501e630cc09b81f703fa033c12c80f1005d01ae002824c80a7186401480550162014c6c1846100d632241098e1d0251014e01480b100fe01540028d831d0211841c6815b02be05a406f8083038e06fc0e2809b00a60dac16d405384ae032c02940839b063a0c83e8599019615ec37340798052002c00380b102fa04c40c9803700f201ce0038131032605f403f8037000a060419a80b10012005c0ba8e83042634cc099830700ba05e408682668053002c0028007016200240148073030205f40988193006e020c00b8c5f02e900de0038193006e02c2041c0b100f301e467780c280f3075c1b940738052002c032c065000a02c40048071012a05140f386631cb6327403f869503ee14c400b808f084a1122038c0b100121f0c08b8e5b00ba041c7c9811880cb00140384029800a02c4032802900e3067c3e181ba8053002403882031cb600a2038c0050012364404a8e5b020e3e4c16d4065800a001c0c0817f1b22064a01bc1c5050d00a608380828017002c014803700e200140038009000202c42f28073030205dc123817f012601740324073800a002403380951b22080a038c007001204ac0c980678cc6396c07d8694805300240008067056a01c4004800100ce0ad4230800b00aa02c400280070b2a15e4014819f032606ac0dd833d067e01ca014c0b11c3a030c2cd800501e2003c02e8029036d01c60588031919600c2033c067006f002c0048001016201c4078812b055200da03ac00500ba05840db833b036901c6003805d02c217ac002811903f606dc04586630a621a442fa80db0c55019e00580b100ce06ac078820c80cf02c400480010016001403382af000e0154038819f0256064c0dd833d067e0af4039c04105a501c60388c990c3a01be03780c280e300140038c1f0301019e05885950b36003c00280070c46033431b85e50c3a1a3c04b84250a320a62020cf890382072406e8af101910086805814480170f740058b690185002e0038033001200040d282a9035207fc16c8005188a0252003c01d00ce001c02e800b0082001c058805d003a019c00580210012030c332829f1e39001e004801d0002008403380c3000e07fc1548665016215dc2d8800503f200742fa80b902ae061c85840678162001c006806701e205ba033c0b1000e0084061800d00ce199414f857700123874560863c80cf4094095404180821b9202fc5110439))) (q (q (ReplayFast.packedGroup 6 0x2400085ef079209ba003c0090966000a000c00300020074003800b0096010c0458017001a004a00bc93b022d003600e8003009606e4791800d1835002e0008007001609f400f8015002e0a5a00fc001000e007400cc0410261005e0008007001609f400a8f230091005600185f5014d002e00e80030406002c0bf401380120074001804b02ea04c472e81ad054d0036212821f0005001e00e80030256002c0c940018006002478d800700260034004812b0006000406186650552236c26b8047179614c473b81928027000c0bd8008801b0034007c041039900360018009079211bc13e8003001208d403d8114800f001c006819302de0484009801c801b001c007800d00c20582006c01d001a001c0078013853e000c00482bb1622322a007c17903fe04e400e816b1b220cd400784250146306a007c27d000600241e485ef08b201ec0628234800f000c00381ff0017198c24d85410d22088c28c4007867641fc0fd8057022d000e02e80070042005400780030a82198c005849b09aa044428d81331836109479185f500260cec19a801702de0ab418f8689012e175c07181aa802f000c0588015000e1504010849b0a36198c00584d502663c8c2fa8bcb00260cec19a8029002e06d41568d57063d005e08f8e44800f008400a8013067a0cfc00780b1000600940038009041e07a40958117005201740fd81c515e2389c83e82b90762005c13d863b054206e421485188027003c0018021002a396c038812a801f001c146800300f2001c01980150042000c005833506760224331849b0a823c8c60d84d50bea109408885e70bae025c040862b02d5000e0078b1b001e00240838021002a000c01280b1002614047148dbb1e120df407a83b500ca060c19a833b06d609d400c8f93003e057c144401f80ba01b200cc00300121d8c2988f0903060054095818f037605bc331815905661a4409985f512d60c7a009c005002a0084007802500ca0cfc00c81a1042a04ac00982810eb6159405d836a803302c400481071f2601740048107002a02c408c802f03ba07ea007c00f003200a400a8025000a068411680130502159200cc00f0162002408380030a0236ec1be83a3076a00a40c78018801f007c0078021002a0cec01381fd0312198c7dd806f0d25009e0048003020e36ec1d18015004202c42f38026803f003c05880330012041c0018163019e14046dd837d07460ed400cce1d0142030a007c03300420054012855d001e05ac127805100721592007c021002a0cec0074015804a001c00a802b000e00540ba8131001205dc0108019032600cc0bc9023020e007c07984bd01ea1c6c04687e4803f002400380050032064c0198179026200540ba8177004a05f4811810700423b9c13a81cb06ce0cdc19c85ed040a000c00583a3003e01ec03e802d02b203d410e8f130c5a135c209824b0ace06742e98ff3174500b60108025000e05f4098801502ea001400c8193006605e400481772046041c1d1801f03960d9c0aa830505760a1a00fcd330166112200cc225006e001c0028015039605d409880b1004a05f4102802106ce01cc76b8d8308f6020a00ac007026200940be80030042002400c8f09017e060c00a817906ce007c0c9803700fe3a0c183815a803f2c6c00cc007026200a40c9803300ba05e48058160802b001c098802502fa00cc0c9807f006e02c401083a3005a05fc027832903ea0582007cc630041000e00380030162005402e800f003e179c00c8e1d0186232c04282c2803f000c0038033001e009401080b104e607a40be907f02e1000e02e8025002a001c00781b9008602c40ca82730346166c06188cb03e607ac1228bb70896000c311400f802a00940588009020e003c019805d032a09cc2cd8037003e00be033814e803f02c4139802504d20162007c05d003e002408380b1001e06d47c9816e801f007c0048107002a3bd41d18025002a00840588e1d0b2a166c0618631006e232c19d869503d6003c60f8012804f00f42ca401f800e017400c8021004a02c400f88cb0186068c0be81d5188a05c200fc015004a001c058800903d6013413981a3088a030c21285e700b5005600a8b1b004e0014003802f00ea005405881d1038a11cc00f402f804e017400a8021006200bc3e1813c80630344010402f802a001c010802f00ae04c2017c021004a311403285ed00c5009e02e80070066009400a8619004202c4013811902c207ec10d81ef016a04840458663047614c4740845f056201c4348833f067a027c70e85fc804f096c0198025002a02c444882730061005600a803300ba00a40908243004d00a60298020804f0094058889104e635ca00ac05d004e00d40178015005100d6010802502420b1c60f814c802b009c0108025005e005444886d903c100560588015016209cc010800b0022307c09582ab007500be01280b102de05c41398e26804f001c00c8007004201541108021004a02c4622817102d609cc008861d088a179c1454021800a009c01981f900ba00840db402780ba00140cf81b7016207140048005028a00940f38e8304263e4c00280070302002404a864d020e396c2a080771d363182012c00b000e00140048001004a00d4013809503021c4c5e54027805e009c03481ba804f00bc02e80270012009400380010162) (ReplayFast.packedGroup 3 0xa4c34c80c2802b0064001800d009606ec0e6827d002a3d6200cc0170006003402580090002041c00c81210356402c0b782931932030a00cc003001a012c02040178016000c006804b003a00640c9400d801600740068013002e05f40bb817502620a9c134878e802f002c0068013002e07ec0f780bd029d005e000800d0026002402f800301ea02a415f4013801206b4001400d80160024000800500060034147822d03d60f0c07980f5032205040f1400d801600240008107003a000c00680c30b02178c7fc876f00890036005801d001a07ec0a6814f1d760582006c01b19320074001817d032600fc0ba400b8006)) (q (ReplayFast.packedGroup 2 0x260008005033e05140028099036e081c005800903ed002e07480028013000c00480230b4a00446c183a30016128c54c85a88017000c00484c301ea11bc15f4001800600240008107001a012c69a80150016004400781aa8017002c001800d0096005c0048001020e34d400a82c7112207840ea900b02e2) (ReplayFast.packedGroup 1 0x38540008fbd0005000602e8001000a002400381e6801300140008095000610ec00e81810012012c0fb80130179))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24983 : (runProg 6 (evenMask 217) (s24983,get4 s24983 0) p24983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h54 h58 h61 h64 h76 h78 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24983 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z5795 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,(R Z7823 u104 104),Z1822,Z1822⟩,(R u117 Z2853 117)⟩,⟨⟨Z268,Z5235,Z268,Z268⟩,⟨(R Z1203 u20 20),Z6763,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2041,(R Z3120 u128 128)⟩,⟨⟨Z459,Z5402,Z459,Z459⟩,⟨(R u84 Z1438 84),(R Z6997 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2279,Z3649⟩,⟨⟨(R u71 Z751 71),Z5667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),(R Z7358 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2535 121),Z4447⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4946 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z5818,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z1869 u104 104) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z322 71),Z5285,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R (R Z6816 u52 52) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2117 121),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u12 Z551 12),Z5549,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1497 u125 125),Z7070,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2332,(R Z4060 u78 78)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5687,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1706,Z7461,Z1706,Z1706⟩,(R Z2607 u116 116),Z4505⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4996 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5855,Z1119,Z1119⟩,Z1931,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z339 7),Z5353,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,(R Z6858 u104 104),Z1322,Z1322⟩,Z2186,Z3384⟩,⟨⟨Z625,Z5590,Z625,Z625⟩,⟨(R Z1574 u27 27),(R Z7131 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2413,Z4243⟩,⟨⟨Z873,Z5715,Z873,Z873⟩,⟨Z1750,(R (R Z7665 u52 52) u116 116),Z1750,Z1750⟩,(R Z2663 u116 116),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5030 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),Z6733,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1984 7),(R u57 Z3029 57)⟩,⟨⟨(R u65 Z415 65),Z5380,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1386 91),(R (R Z6883 u52 52) u116 116),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2247,Z3501⟩,⟨⟨(R u7 Z707 7),Z5636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z7198,Z1614,Z1614⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4295⟩,⟨⟨(R u84 Z906 84),(R Z5760 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1773,Z1773⟩,(R u126 (R u117 Z2800 117) 126),Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5800 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1829,(R (R Z7832 u52 52) u116 116),Z1829,Z1829⟩,Z2860⟩,⟨⟨Z289,Z5248,Z289,Z289⟩,⟨(R u84 Z1213 84),Z6772,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2045,(R u126 Z3208 126)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5417,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7007 u52 52) u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2289 u107 107),Z3690⟩,⟨⟨(R u12 Z771 12),(R Z5672 u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1663 1),(R (R Z7386 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2544 117) 121),Z4463⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4967 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5825,Z1079,Z1079⟩,Z1876,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z327 71),Z5290,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z6841 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2131 u107 107),Z3318⟩,⟨⟨(R u12 Z559 12),(R Z5557 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1533 126),Z7075,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R Z2342 u110 110) u125 125),(R Z4103 u78 78)⟩,⟨⟨(R u1 Z823 1),Z5692,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z7483,Z1723,Z1723⟩,(R Z2612 u116 116),Z4510⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5002 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z5868,Z1125,Z1125⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z343 7),Z5358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1338,(R Z6864 u104 104),Z1338,Z1338⟩,Z2195,Z3390⟩,⟨⟨(R Z647 u78 78),Z5595,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1583,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1583,Z1583⟩,Z2431,Z4248⟩,⟨⟨Z884,Z5730,Z884,Z884⟩,⟨Z1755,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1755,Z1755⟩,(R u117 Z2748 117),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5040 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),Z6745,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1992 7),(R u121 Z3046 121)⟩,⟨⟨(R u65 Z424 65),(R Z5384 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),(R (R Z6899 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u12 Z2251 12),Z3522⟩,⟨⟨(R u7 Z719 7),Z5652,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7250 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2487,Z4307⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5767,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1788,(R (R Z7774 u52 52) u116 116),Z1788,Z1788⟩,(R u126 Z2809 126),Z4665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4928 u78 78) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5806 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1839 u52 52) u164 164),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u117 Z2865 117)⟩,⟨⟨Z296,(R Z5259 u107 107),Z296,Z296⟩,⟨(R u84 Z1221 84),(R Z6788 u104 104),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2053,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z493,Z5522,Z493,Z493⟩,⟨Z1475,(R Z7048 u104 104),Z1475,Z1475⟩,(R (R Z2293 u76 76) u107 107),Z3823⟩,⟨⟨(R u12 Z777 12),(R Z5677 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1692 65),(R (R Z7442 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2551 117) 121),Z4476⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4983 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5835,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u117 Z1905 117),(R u57 Z2939 57)⟩,⟨⟨(R u71 Z331 71),Z5305,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6845 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3326⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z5570,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u126 Z1544 126),Z7079,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2401,(R Z4116 u78 78)⟩,⟨⟨(R u65 Z845 65),Z5699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1731,(R (R (R Z7529 u28 28) u52 52) u116 116),Z1731,Z1731⟩,(R (R Z2634 u52 52) u179 179),Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5015 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R Z6286 u52 52) u116 116),Z1129,Z1129⟩,Z1969,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z363 71),(R Z5364 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),Z6868,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2210 u171 171),Z3447⟩,⟨⟨Z653,Z5615,Z653,Z653⟩,⟨(R u91 Z1591 91),(R (R Z7156 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2443,Z4271⟩,⟨⟨(R u84 Z892 84),Z5746,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,(R Z7737 u28 28),Z1759,Z1759⟩,(R u117 Z2758 117),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5054 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6754 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2019 71),(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u65 Z431 65),(R Z5389 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1421 91),(R Z6922 u28 28),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u12 Z2255 12),Z3610⟩,⟨⟨(R u71 Z736 71),Z5657,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1635,Z1635⟩,(R (R Z2505 u104 104) u128 128),Z4414⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z5781,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1813 u107 107),(R Z7798 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2816 126),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4936 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u53 53),(R Z5814 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R (R Z1865 u104 104) u116 116),Z2878⟩,⟨⟨(R u71 Z318 71),Z5276,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1227 84),Z6798,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2089 57),Z3255⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5527,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1487,(R Z7058 u28 28),Z1487,Z1487⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5681,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1700 65),(R Z7449 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4491⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4992 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z5845,Z1104,Z1104⟩,Z1919,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),Z5338,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6851 u104 104),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2166,Z3372⟩,⟨⟨Z615,Z5586,Z615,Z615⟩,⟨Z1556,(R Z7113 u104 104),Z1556,Z1556⟩,Z2406,Z4223⟩,⟨⟨(R u65 Z856 65),Z5707,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z7648 u28 28),Z1743,Z1743⟩,Z2658,Z4581⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5021 u78 78) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z6702 u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z1975 u110 110),Z3018⟩,⟨⟨(R Z386 u104 104),Z5374,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1377 91),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2243,Z3489⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5626,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1597 91),(R Z7178 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2452 u107 107),(R Z4279 u107 107)⟩,⟨⟨(R u84 Z902 84),(R Z5754 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,(R (R (R Z7752 u28 28) u52 52) u116 116),Z1763,Z1763⟩,(R (R u117 Z2767 117) u125 125),Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5206,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1191,(R Z6759 u104 104),Z1191,Z1191⟩,Z2031,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z452 12),Z5394,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1427 91),Z6943,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2259,Z3641⟩,⟨⟨(R u71 Z745 71),(R Z5663 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,Z7287,Z1644,Z1644⟩,(R u57 Z2515 57),Z4430⟩,⟨⟨(R u84 Z999 84),(R Z5790 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),(R Z7808 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2831,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4723,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z5796 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1823,(R (R (R Z7825 u52 52) u104 104) u116 116),Z1823,Z1823⟩,(R u117 Z2854 117)⟩,⟨⟨Z269,Z5239,Z269,Z269⟩,⟨(R Z1205 u20 20),Z6766,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2042,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z476,Z5406,Z476,Z476⟩,⟨Z1447,(R Z6998 u28 28),Z1447,Z1447⟩,Z2280,Z3651⟩,⟨⟨Z758,Z5669,Z758,Z758⟩,⟨(R Z1656 u128 128),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 (R u117 Z2538 117) 121),Z4450⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4947 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5820,Z1070,Z1070⟩,(R (R Z1870 u104 104) u116 116),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z324 71),Z5286,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),Z6822,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2119 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u12 Z553 12),(R Z5551 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1498 u125 125),(R Z7072 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2334,(R Z4074 u78 78)⟩,⟨⟨Z811,Z5688,Z811,Z811⟩,⟨Z1712,Z7468,Z1712,Z1712⟩,(R Z2608 u116 116),Z4506⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4997 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5860,Z1121,Z1121⟩,Z1937,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z340 7),(R Z5354 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,Z6859,Z1331,Z1331⟩,(R Z2187 u110 110),Z3385⟩,⟨⟨Z638,Z5591,Z638,Z638⟩,⟨(R Z1578 u27 27),(R (R Z7132 u28 28) u104 104),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2423,Z4245⟩,⟨⟨Z881,(R Z5718 u107 107),Z881,Z881⟩,⟨Z1752,(R Z7688 u28 28),Z1752,Z1752⟩,(R Z2664 u116 116),(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5033 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1149 7),(R Z6738 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1986 7),(R u57 Z3030 57)⟩,⟨⟨(R u65 Z418 65),Z5381,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1387 91),Z6889,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2248,Z3505⟩,⟨⟨(R u7 Z710 7),Z5641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z7199,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4303⟩,⟨⟨Z909,Z5761,Z909,Z909⟩,⟨Z1779,(R (R (R Z7766 u28 28) u52 52) u116 116),Z1779,Z1779⟩,(R u126 (R u117 Z2803 117) 126),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5801 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1831,(R (R Z7840 u52 52) u116 116),Z1831,Z1831⟩,(R u117 Z2862 117)⟩,⟨⟨Z292,(R Z5249 u107 107),Z292,Z292⟩,⟨(R u84 Z1215 84),(R Z6774 u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2046,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z5509,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7034 u52 52) u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R Z2290 u76 76) u107 107),Z3696⟩,⟨⟨Z772,(R Z5673 u107 107),Z772,Z772⟩,⟨(R u1 Z1666 1),(R (R (R Z7390 u52 52) u104 104) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z4464⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4971 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,Z5826,Z1082,Z1082⟩,(R Z1894 u53 53),(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u71 Z328 71),Z5293,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R Z6842 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2136,Z3319⟩,⟨⟨(R u12 Z561 12),Z5560,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1535 126),Z7076,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R Z2344 u110 110) u125 125),(R Z4113 u78 78)⟩,⟨⟨(R u1 Z825 1),Z5693,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R (R Z7484 u52 52) u116 116),Z1724,Z1724⟩,Z2613,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5010 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z5872,Z1126,Z1126⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z344 7),Z5360,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,Z6865,Z1339,Z1339⟩,Z2198,Z3425⟩,⟨⟨(R Z649 u78 78),Z5596,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1584 91),(R Z7136 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2435,Z4258⟩,⟨⟨(R Z885 u20 20),Z5736,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,Z7698,Z1756,Z1756⟩,(R u117 Z2749 117),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5045 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6746 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1996 7),(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u65 Z427 65),(R Z5385 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R Z6907 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u12 Z2252 12),Z3545⟩,⟨⟨(R u7 Z723 7),Z5653,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7252 u28 28) u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z4308⟩,⟨⟨(R Z940 u20 20),Z5772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R (R Z7780 u52 52) u116 116),Z1791,Z1791⟩,(R u126 Z2812 126),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4929 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5808 u107 107),Z1023,Z1023⟩,⟨Z1846,(R (R Z7849 u52 52) u116 116),Z1846,Z1846⟩,(R u117 Z2866 117)⟩,⟨⟨(R Z297 u78 78),Z5266,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1223,Z6789,Z1223,Z1223⟩,Z2054,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u12 Z500 12),(R Z5523 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1476,Z7049,Z1476,Z1476⟩,(R Z2294 u76 76),Z3825⟩,⟨⟨Z782,(R Z5678 u107 107),Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z7445 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4986 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5836,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u117 Z1909 117),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z332 71),Z5310,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3351⟩,⟨⟨Z599,Z5575,Z599,Z599⟩,⟨(R Z1547 u78 78),(R Z7097 u28 28),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2402,Z4203⟩,⟨⟨(R u65 Z847 65),Z5700,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R Z7593 u28 28),Z1734,Z1734⟩,(R (R Z2635 u52 52) u179 179),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5016 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z6622 u52 52) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z1971 u104 104) u110 110),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z365 71),Z5371,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1373 91),(R Z6869 u104 104),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2212 u171 171),Z3469⟩,⟨⟨Z654,(R Z5617 u107 107),Z654,Z654⟩,⟨(R u91 Z1592 91),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2448 u107 107),Z4275⟩,⟨⟨(R u84 Z894 84),Z5750,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1760,(R (R (R Z7739 u28 28) u52 52) u116 116),Z1760,Z1760⟩,(R u117 Z2761 117),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5056 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z6755,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2021 71),Z3071⟩,⟨⟨Z436,Z5390,Z436,Z436⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6926,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2256,Z3611⟩,⟨⟨(R u71 Z739 71),Z5658,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z7256 u28 28),Z1637,Z1637⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z4415⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z5786,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1814,Z7799,Z1814,Z1814⟩,(R u126 Z2818 126),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4940 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z5815 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z1866 u104 104),Z2888⟩,⟨⟨(R u71 Z319 71),(R Z5277 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,Z6806,Z1232,Z1232⟩,(R u57 Z2095 57),Z3256⟩,⟨⟨(R u12 Z547 12),Z5530,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1490,Z7061,Z1490,Z1490⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3911⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5682,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1701 65),(R Z7450 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4492⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4993 u78 78) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5850,Z1107,Z1107⟩,Z1924,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),Z5340,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6853,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2177,Z3373⟩,⟨⟨Z618,Z5587,Z618,Z618⟩,⟨Z1557,(R Z7118 u28 28),Z1557,Z1557⟩,Z2407,Z4224⟩,⟨⟨Z859,(R Z5708 u107 107),Z859,Z859⟩,⟨Z1744,(R Z7649 u28 28),Z1744,Z1744⟩,(R Z2660 u116 116),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5023 u78 78) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z6724,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z1976 u104 104) u110 110),(R u57 Z3019 57)⟩,⟨⟨Z387,Z5375,Z387,Z387⟩,⟨(R u91 Z1378 91),Z6878,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2244,Z3495⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5627,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1598 91),(R Z7192 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2453 u107 107),Z4283⟩,⟨⟨(R u84 Z903 84),(R Z5755 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1764,(R (R Z7759 u28 28) u104 104),Z1764,Z1764⟩,(R (R u117 Z2769 117) u125 125),Z4628⟩⟩,⟨⟨⟨Z247,Z5207,Z247,Z247⟩,⟨Z1196,Z6760,Z1196,Z1196⟩,Z2032,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u12 Z453 12),Z5395,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6982 u28 28),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R u12 Z2260 12),Z3642⟩,⟨⟨(R u71 Z746 71),Z5664,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R (R Z7288 u52 52) u116 116),Z1646,Z1646⟩,(R u57 Z2516 57),(R Z4434 u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z5791 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,(R (R (R Z7810 u52 52) u104 104) u116 116),Z1818,Z1818⟩,Z2832,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z5797 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R (R Z7828 u52 52) u116 116),Z1825,Z1825⟩,(R u117 Z2855 117)⟩,⟨⟨Z270,Z5245,Z270,Z270⟩,⟨(R Z1207 u20 20),(R Z6769 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2043,(R u126 Z3204 126)⟩,⟨⟨Z486,Z5410,Z486,Z486⟩,⟨Z1459,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1459,Z1459⟩,Z2282,Z3663⟩,⟨⟨Z761,Z5670,Z761,Z761⟩,⟨(R Z1657 u128 128),(R (R Z7375 u52 52) u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2541 121),Z4451⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4950 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5821,Z1076,Z1076⟩,Z1871,Z2908⟩,⟨⟨(R u71 Z325 71),Z5287,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z6827 u52 52) u116 116),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u121 Z2126 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u12 Z555 12),(R Z5552 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1499 u125 125),Z7073,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2336,(R Z4083 u78 78)⟩,⟨⟨(R u1 Z814 1),Z5690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z7471,Z1715,Z1715⟩,(R Z2610 u116 116),Z4507⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4999 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,Z5862,Z1123,Z1123⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z341 7),Z5355,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1336,(R (R Z6861 u52 52) u116 116),Z1336,Z1336⟩,(R Z2188 u110 110),Z3386⟩,⟨⟨Z644,Z5592,Z644,Z644⟩,⟨(R Z1579 u27 27),(R Z7133 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2429,Z4246⟩,⟨⟨Z882,(R Z5723 u107 107),Z882,Z882⟩,⟨Z1753,(R (R Z7692 u28 28) u104 104),Z1753,Z1753⟩,Z2665,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5034 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1158 71),(R Z6743 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1987 7),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z421 65),(R Z5382 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1388 91),(R Z6891 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u12 Z2249 12),Z3517⟩,⟨⟨(R u7 Z713 7),Z5645,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7217 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4305⟩,⟨⟨Z915,Z5765,Z915,Z915⟩,⟨Z1782,(R Z7767 u28 28),Z1782,Z1782⟩,(R u126 (R u117 Z2806 117) 126),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4921 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5802 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1833,(R (R (R Z7844 u52 52) u104 104) u116 116),Z1833,Z1833⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z294 u78 78),Z5251,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1219 84),(R Z6783 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2047,Z3211⟩,⟨⟨(R Z490 u76 76),Z5519,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7043 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R Z2291 u76 76) u107 107),Z3754⟩,⟨⟨Z774,(R Z5674 u107 107),Z774,Z774⟩,⟨(R u1 Z1672 1),(R Z7413 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),Z4466⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4977 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5829,Z1088,Z1088⟩,(R u117 Z1900 117),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨⟨(R u71 Z329 71),Z5296,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6843 u28 28) u104 104),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2151,Z3321⟩,⟨⟨(R u12 Z564 12),Z5561,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1539 126),(R Z7077 u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2345 u110 110) u125 125),(R Z4114 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R Z7486 u52 52) u116 116),Z1726,Z1726⟩,Z2629,Z4531⟩⟩,⟨⟨⟨Z88,(R (R Z5012 u78 78) u107 107),Z88,Z88⟩,⟨Z1127,Z6002,Z1127,Z1127⟩,Z1956,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z361 71),Z5361,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,Z6866,Z1340,Z1340⟩,Z2206,Z3443⟩,⟨⟨(R Z650 u78 78),Z5606,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1585 91),Z7142,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2437,Z4262⟩,⟨⟨(R Z887 u20 20),Z5741,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R (R Z7703 u52 52) u116 116),Z1757,Z1757⟩,(R u117 Z2755 117),(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5046 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z6748,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2016 71),(R u121 Z3055 121)⟩,⟨⟨(R u65 Z428 65),(R Z5387 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),Z6918,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2253,Z3546⟩,⟨⟨(R u7 Z725 7),(R Z5654 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R Z7253 u28 28),Z1633,Z1633⟩,(R (R Z2503 u110 110) u128 128),(R Z4388 u107 107)⟩,⟨⟨(R u84 Z944 84),Z5773,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1794,(R (R (R Z7789 u52 52) u104 104) u116 116),Z1794,Z1794⟩,(R u126 Z2813 126),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4930 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z5809 u107 107),Z1025,Z1025⟩,Z1848,Z2868⟩,⟨⟨(R Z298 u78 78),(R Z5268 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1225 84),Z6790,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2083,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z519 u27 27),Z5524,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1481,Z7050,Z1481,Z1481⟩,Z2295,Z3854⟩,⟨⟨Z794,(R Z5679 u107 107),Z794,Z794⟩,⟨(R u65 Z1695 65),(R Z7446 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4989 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5837,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u117 Z1911 117),(R u57 Z2941 57)⟩,⟨⟨(R u71 Z333 71),Z5312,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z6849,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3353⟩,⟨⟨Z603,Z5579,Z603,Z603⟩,⟨Z1553,Z7106,Z1553,Z1553⟩,Z2403,Z4211⟩,⟨⟨(R u65 Z849 65),Z5701,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1740,Z1740⟩,Z2651,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5019 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z6666 u52 52) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z1972 u104 104) u110 110),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z366 71),Z5372,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),(R (R Z6872 u52 52) u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2215 u171 171),Z3470⟩,⟨⟨Z657,(R Z5618 u107 107),Z657,Z657⟩,⟨Z1594,Z7167,Z1594,Z1594⟩,(R Z2449 u107 107),Z4276⟩,⟨⟨Z897,Z5752,Z897,Z897⟩,⟨Z1761,(R Z7740 u28 28),Z1761,Z1761⟩,(R u117 Z2764 117),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5198,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6757,Z1182,Z1182⟩,(R u71 Z2022 71),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z440,Z5391,Z440,Z440⟩,⟨(R u91 Z1424 91),(R (R Z6930 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u12 Z2257 12),Z3613⟩,⟨⟨(R u71 Z740 71),Z5660,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R (R Z7276 u52 52) u116 116),Z1638,Z1638⟩,Z2507,Z4416⟩,⟨⟨(R u84 Z997 84),Z5788,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u107 107),(R (R Z7801 u52 52) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2825,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4941 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z5816 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z1867 u104 104) u116 116),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),(R Z5283 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z6808 u28 28),Z1235,Z1235⟩,(R u57 Z2097 57),Z3257⟩,⟨⟨(R u12 Z548 12),Z5531,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1495 u125 125),(R Z7063 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z3939 u107 107)⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5685,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1703 65),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596,Z4494⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4994 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5851,Z1108,Z1108⟩,Z1925,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z337 7),Z5350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6854 u52 52) u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2183 u110 110),Z3380⟩,⟨⟨Z620,Z5588,Z620,Z620⟩,⟨Z1562,(R Z7129 u28 28),Z1562,Z1562⟩,Z2408,Z4227⟩,⟨⟨Z864,Z5710,Z864,Z864⟩,⟨Z1746,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1746,Z1746⟩,(R Z2661 u116 116),Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5027 u78 78) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z6729 u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1977,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),Z5376,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z6879 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2245,Z3498⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5629,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1603,Z7195,Z1603,Z1603⟩,Z2454,Z4287⟩,⟨⟨(R u84 Z904 84),(R Z5756 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z1765,Z1765⟩,(R (R u117 Z2770 117) u125 125),Z4631⟩⟩,⟨⟨⟨Z265,Z5227,Z265,Z265⟩,⟨Z1197,Z6761,Z1197,Z1197⟩,Z2036,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u12 Z456 12),Z5396,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1431 84),(R (R Z6990 u52 52) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u12 Z2261 12),Z3644⟩,⟨⟨(R u71 Z748 71),Z5665,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z7297 u28 28),Z1649,Z1649⟩,(R u57 Z2521 57),Z4440⟩,⟨⟨(R u84 Z1002 84),(R Z5793 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R (R Z7813 u52 52) u116 116),Z1819,Z1819⟩,(R Z2848 u53 53),Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1017 84),(R Z5799 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,(R (R Z7830 u52 52) u116 116),Z1827,Z1827⟩,Z2856⟩,⟨⟨Z286,Z5247,Z286,Z286⟩,⟨(R u84 Z1209 84),Z6770,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2044,(R u126 Z3206 126)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5415,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1461,(R Z7004 u104 104),Z1461,Z1461⟩,Z2285,Z3689⟩,⟨⟨(R u12 Z770 12),Z5671,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1658 u128 128),(R (R Z7381 u52 52) u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2542 121),Z4462⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4951 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z5823,Z1077,Z1077⟩,Z1873,(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨⟨(R u71 Z326 71),Z5289,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),Z6832,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2128 121),(R Z3263 u125 125)⟩,⟨⟨(R u12 Z557 12),(R Z5556 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1530 126),Z7074,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2339,(R Z4084 u78 78)⟩,⟨⟨(R u1 Z817 1),Z5691,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R Z7472 u52 52) u116 116),Z1718,Z1718⟩,Z2611,Z4508⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5000 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z5866,Z1124,Z1124⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z342 7),Z5357,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,Z6863,Z1337,Z1337⟩,Z2190,Z3388⟩,⟨⟨(R Z646 u78 78),Z5593,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1580 91),(R Z7134 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2430,Z4247⟩,⟨⟨Z883,Z5726,Z883,Z883⟩,⟨Z1754,(R Z7693 u28 28),Z1754,Z1754⟩,(R u117 Z2746 117),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5037 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1163 71),Z6744,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1990 7),(R u121 Z3045 121)⟩,⟨⟨(R u65 Z422 65),(R Z5383 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1389 91),Z6895,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2250,Z3519⟩,⟨⟨(R u7 Z716 7),Z5650,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7238 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4306⟩,⟨⟨Z917,Z5766,Z917,Z917⟩,⟨Z1787,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1787,Z1787⟩,(R u126 (R u117 Z2807 117) 126),Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4927 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5805 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1836,(R (R (R Z7846 u52 52) u104 104) u116 116),Z1836,Z1836⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z295 u78 78),Z5256,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1220 84),Z6786,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2052,Z3231⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z5521,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7046,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2292 u76 76) u107 107),Z3756⟩,⟨⟨(R u12 Z775 12),(R Z5675 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1689 65),Z7420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2550 117) 121),Z4475⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4979 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5830,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u117 Z1903 117),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨⟨(R u71 Z330 71),Z5301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6844 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3325⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5564,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u126 Z1541 126),Z7078,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2346 u110 110) u125 125),(R Z4115 u78 78)⟩,⟨⟨(R u65 Z843 65),Z5696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R Z7528 u28 28),Z1729,Z1729⟩,Z2632,Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5013 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,(R (R Z6162 u52 52) u116 116),Z1128,Z1128⟩,Z1957,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z362 71),Z5363,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),(R (R Z6867 u52 52) u116 116),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2207,Z3446⟩,⟨⟨Z651,(R Z5608 u107 107),Z651,Z651⟩,⟨(R u91 Z1586 91),Z7155,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2441,Z4267⟩,⟨⟨(R u84 Z891 84),Z5745,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R (R Z7736 u28 28) u104 104),Z1758,Z1758⟩,(R u117 Z2757 117),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5049 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z6753,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2018 71),(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u65 Z430 65),(R Z5388 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),Z6920,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2254,Z3609⟩,⟨⟨(R u71 Z733 71),Z5655,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,(R Z7254 u28 28),Z1634,Z1634⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),Z4403⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5777,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1797,(R (R Z7794 u52 52) u116 116),Z1797,Z1797⟩,(R u126 Z2815 126),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4935 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u53 53),(R Z5810 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z1859,Z2876⟩,⟨⟨(R u7 Z317 7),Z5275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1226 84),(R (R Z6791 u52 52) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2086 57),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u91 Z531 91),Z5526,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1485,Z7053,Z1485,Z1485⟩,Z2310,Z3866⟩,⟨⟨Z804,Z5680,Z804,Z804⟩,⟨(R u65 Z1698 65),(R (R Z7448 u28 28) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4486⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4991 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5841,Z1103,Z1103⟩,(R u117 Z1914 117),(R u57 Z2945 57)⟩,⟨⟨Z334,Z5332,Z334,Z334⟩,⟨Z1288,Z6850,Z1288,Z1288⟩,Z2164,Z3359⟩,⟨⟨Z609,Z5584,Z609,Z609⟩,⟨Z1555,Z7112,Z1555,Z1555⟩,Z2404,Z4215⟩,⟨⟨(R u65 Z854 65),Z5705,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,(R Z7624 u104 104),Z1741,Z1741⟩,Z2656,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5020 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z1974 u104 104) u110 110),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z368 71),(R Z5373 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1376 91),(R Z6874 u104 104),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2242,Z3473⟩,⟨⟨Z663,(R Z5623 u107 107),Z663,Z663⟩,⟨Z1595,(R (R Z7168 u52 52) u116 116),Z1595,Z1595⟩,(R Z2450 u107 107),(R Z4278 u107 107)⟩,⟨⟨(R u84 Z901 84),(R Z5753 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1762,(R (R (R Z7746 u28 28) u52 52) u116 116),Z1762,Z1762⟩,(R (R u117 Z2766 117) u125 125),(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,Z6758,Z1184,Z1184⟩,(R u71 Z2023 71),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,Z5392,Z446,Z446⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6936 u28 28),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u12 Z2258 12),Z3632⟩,⟨⟨(R u71 Z742 71),Z5661,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R (R (R Z7285 u52 52) u104 104) u116 116),Z1640,Z1640⟩,(R u57 Z2509 57),Z4422⟩,⟨⟨(R u84 Z998 84),(R Z5789 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1816 u107 107),(R (R Z7806 u52 52) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2830,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4944 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z5817,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z1868 u116 116),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),(R Z5284 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z6811,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2115 121),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u12 Z550 12),Z5540,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1496 u125 125),Z7069,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4056 u78 78)⟩,⟨⟨(R Z809 u76 76),Z5686,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z7458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2605,Z4496⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4995 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z5852,Z1110,Z1110⟩,Z1928,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z338 7),Z5352,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6856,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2185 u110 110),Z3382⟩,⟨⟨Z621,(R Z5589 u107 107),Z621,Z621⟩,⟨Z1563,(R Z7130 u28 28),Z1563,Z1563⟩,Z2412,Z4231⟩,⟨⟨Z871,Z5714,Z871,Z871⟩,⟨Z1749,(R (R Z7658 u52 52) u116 116),Z1749,Z1749⟩,(R Z2662 u116 116),Z4584⟩⟩,⟨⟨⟨Z141,(R Z5029 u78 78),Z141,Z141⟩,⟨(R u7 Z1146 7),Z6732,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1981 7),(R u57 Z3021 57)⟩,⟨⟨(R u1 Z392 1),Z5377,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1385 91),(R (R Z6881 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u12 Z2246 12),Z3500⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5630,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z7197 u104 104),Z1606,Z1606⟩,Z2459,Z4291⟩,⟨⟨(R u84 Z905 84),(R Z5759 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R Z7763 u28 28),Z1770,Z1770⟩,(R (R u117 Z2771 117) u125 125),Z4640⟩⟩,⟨⟨⟨Z267,Z5233,Z267,Z267⟩,⟨Z1202,(R (R Z6762 u52 52) u116 116),Z1202,Z1202⟩,Z2038,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z457,Z5401,Z457,Z457⟩,⟨(R u84 Z1435 84),(R (R Z6996 u28 28) u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u12 Z2262 12),Z3645⟩,⟨⟨(R u71 Z749 71),Z5666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),(R (R Z7351 u52 52) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2522 57),Z4446⟩,⟨⟨(R u84 Z1004 84),(R Z5794 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,(R (R Z7815 u52 52) u116 116),Z1820,Z1820⟩,(R u117 Z2852 117),Z4721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24983 ok24983)
