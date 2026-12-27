import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281906409524) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 1026919677798301748) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1103469879971020826) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 7453232287984164061210) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 1080969472745799744) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 126450682921014) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 1103500668712976446) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 7453277332776530870314) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 1035953265466703883) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 9150620994035402981440) (lf 12953460911) (lf 12953460911)) (node (lf 7986683975) (lf 792726996127137800) (lf 7986683975) (lf 7986683975)) (lf 3178773)) (node (node (lf 85232590957989897410068490) (lf 8634103132980131954716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 8855491124144743727206) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 7453277316283856453644) (lf 53332690018337) (lf 53332690018337)) (lf 3285391))) (node (node (node (lf 1204359) (lf 116553870131207) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 1026919677798481972) (lf 106113677893777) (lf 106113677893777)) (node (lf 6912794691) (lf 1103500666699710496) (lf 6912794691) (lf 6912794691)) (node (lf 1062978719843958954) (lf 828753601639006240) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253969) (lf 136348502523980) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 1026943867054456886) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418129) (lf 134704133898320) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528440295513) (lf 7453340386469849055280) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 1117019159478976523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 1080990361923141708) (lf 12148170915) (lf 12148170915)) (node (lf 1777877) (lf 909831583300042760) (lf 1777877) (lf 1777877)) (lf 3277089)) (node (node (lf 18143888236565) (lf 1116991671687872556) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 134703462531080) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976446263456) (lf 828747003763834900) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 981870490002604060))) (node (node (node (lf 2483134469) (lf 136347495350279) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 8855419039062914973748) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 134702523793446) (lf 1663051) (lf 1663051)) (node (lf 1925327) (lf 7453250307880231714852) (lf 1925327) (lf 1925327))) (node (node (lf 1433735) (lf 1080980466318344199) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 1116994970222952506) (lf 26941055131661) (lf 26941055131661)) (node (lf 745555) (lf 909808493555515400) (lf 745555) (lf 745555)) (node (lf 2023615) (lf 936859785516154954) (lf 2023615) (lf 2023615))) (node (node (lf 117110136348821) (lf 810733698457960476) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 9150611997831264501844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 7010429357724455305228) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 6936696433977169445004) (lf 116553870311468) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362584096) (lf 1103490769752735756) (lf 4362584096) (lf 4362584096)) (node (lf 15504007331) (lf 7453340371076686266388) (lf 15504007331) (lf 15504007331)) (lf 9060319276))) (node (node (node (lf 1237127) (lf 1116994970222804999) (lf 1237127) (lf 1237127)) (node (lf 10773348923200854310916) (lf 9150666023434607001652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 1103490772168654896) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1026943867054456839) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 9150666026733141884986) (lf 12819243183) (lf 12819243183)) (node (lf 46734747664404) (lf 765699900402040840) (lf 46734747664404) (lf 46734747664404)) (lf 3227913)) (node (node (lf 14564139169) (lf 9150422815860589019164) (lf 14564139169) (lf 14564139169)) (node (lf 16711622837) (lf 9150666044325327929434) (lf 16711622837) (lf 16711622837)) (node (lf 6510338139) (lf 7969687071156861091852) (lf 6510338139) (lf 6510338139)) (lf 3342663)) (node (node (lf 6375858207) (lf 1026943867054456876) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1103496267847827476) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 909828289865531414) (lf 1892455) (lf 1892455)) (lf 131948911886347)))) (node (node (node (node (lf 155659) (lf 1053941277911760948) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 1116991671687888948) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940561512599404548) (lf 1103490770692259866) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098148) (lf 7453277323980437848090) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 42334217674757) (lf 1116998268757737483) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416589991) (lf 981901273039798326) (lf 12416589991) (lf 12416589991)) (node (lf 1712335) (lf 1103500669115629636) (lf 1712335) (lf 1712335)) (node (lf 2007221) (lf 936849888971980842) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 1080989262411497483) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 1026937269984591948) (lf 16174817457) (lf 16174817457)) (node (lf 6375923735) (lf 909820588183601160) (lf 6375923735) (lf 6375923735)) (lf 3227927)) (node (node (lf 102814874558611) (lf 8855473069064303984668) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 134699569741832) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332622901280) (lf 909828289194442764) (lf 53332622901280) (lf 53332622901280)) (lf 9328574471))) (node (node (node (lf 1335435) (lf 119856096297014) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 1116991671688069172) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 1103475378200330276) (lf 15503843527) (lf 15503843527)) (node (lf 131957302051044) (lf 7453277327278972731424) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 647199) (lf 1008922873824018516) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1117015860944044086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078755344) (lf 666609712007053320) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121024600) (lf 8191264192615101841456) (lf 8121024600) (lf 8121024600))) (node (node (lf 12147925139) (lf 1117021358502264839) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 8265123246295321624660) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711950553) (lf 999907975236206600) (lf 16711950553) (lf 16711950553)) (lf 3162407)) (node (node (lf 17594132414484) (lf 119852807667756) (lf 17594132414484) (lf 17594132414484)) (node (lf 96111964126363120197550110) (lf 134705073340424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 6272613642368306118676) (lf 7181475939) (lf 7181475939)) (lf 1035913685531148316))) (node (node (node (lf 4630814725) (lf 864793392365174842) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 8634085131775761973300) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1103496269055787046) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992568866095278) (lf 909828290805055524) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1695919) (lf 1117009263874179083) (lf 1695919) (lf 1695919)) (node (lf 26391299309580) (lf 9150539925943575281722) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698586323) (lf 855766396733407240) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 8486313007608072929308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680279) (lf 8855491114249139077204) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 7674512144379207122956) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 8117414155484147122316) (lf 131948912148524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 134699570495500) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139264581) (lf 828747003898052630) (lf 57731139264581) (lf 57731139264581)) (lf 116553870049291))) (node (node (node (lf 1188959098322862084) (lf 105562445021248) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369412773) (lf 1026922976333217846) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1103503966308384816) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 972878685722574886) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1035951068658057312) (lf 11879587985) (lf 11879587985)) (node (lf 1433771) (lf 8265096213702441074752) (lf 1433771) (lf 1433771)) (node (lf 119311307415701) (lf 792723697592205320) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 118759605059732) (lf 1116978477548535836) (lf 118759605059732) (lf 118759605059732)) (node (lf 16711688377) (lf 9150612004428334268512) (lf 16711688377) (lf 16711688377)) (node (lf 6510338079) (lf 7453205258689818394636) (lf 6510338079) (lf 6510338079)) (lf 3178833)) (node (node (lf 14966595743) (lf 1117015860944044076) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1103472078725873686) (lf 13356277955) (lf 13356277955)) (node (lf 531481937547378726) (lf 101165136936982) (lf 531481937547378726) (lf 531481937547378726)) (lf 98965106638900)))) (node (node (node (node (lf 548899) (lf 1080962875944468532) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 9150422829054728552500) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 1103473178908606496) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181451306) (lf 972878684917268506) (lf 7181451306) (lf 7181451306))) (node (node (lf 81000834017446539126980612) (lf 123154631229516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12349391012) (lf 1053958868151468086) (lf 12349391012) (lf 12349391012)) (node (lf 14966972615) (lf 1103500669249847366) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7453376411968333201450) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1117018059967332363) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1117012562409111628) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 891809487940616200) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 120407194820755) (lf 98959670804524) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 134700912082952) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212065) (lf 7453340366678639755276) (lf 123710025212065) (lf 123710025212065)) (lf 85771235459100))) (node (node (node (lf 1597603) (lf 125353386082358) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 8486457135990288580660) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 1103489671851704356) (lf 14564335815) (lf 14564335815)) (node (lf 16175161519) (lf 7453340377673756033056) (lf 16175161519) (lf 16175161519))) (node (node (lf 1187975) (lf 1026937272333533268) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 1117018059967332406) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079633) (lf 747674506507681800) (lf 16175079633) (lf 16175079633)) (node (lf 2007277) (lf 936853188446388286) (lf 2007277) (lf 2007277))) (node (node (lf 10537312389) (lf 1117024658043895920) (lf 10537312389) (lf 10537312389)) (node (lf 3557179412) (lf 8412724220483030745172) (lf 3557179412) (lf 3557179412)) (node (lf 50033349713947) (lf 5534689831825006821388) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 88521223397525) (lf 128649974431788) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 1103466580496564236) (lf 12953575599) (lf 12953575599)) (node (lf 7181459523) (lf 7969714097152671875092) (lf 7181459523) (lf 7181459523)) (lf 1116978478555529244))) (node (node (node (lf 11074183301) (lf 981886979388424203) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 8634103146174271488052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1103478677137915946) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584153648) (lf 7453376408669798318116) (lf 7584153648) (lf 7584153648))) (node (node (lf 2214731789) (lf 1026940571136852058) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8855446063959214129210) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 747682203089190920) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 7969885257028256448574) (lf 3227907) (lf 3227907))) (node (node (lf 12416376981) (lf 85767007682588) (lf 12416376981) (lf 12416376981)) (node (lf 65425170161687) (lf 8855446081551400173658) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305051) (lf 5682272791614206427148) (lf 15101305051) (lf 15101305051)) (lf 3178821)) (node (node (lf 2214846487) (lf 1035944469373550636) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 1103473178103300116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57181383442468) (lf 828753600967917590) (lf 57181383442468) (lf 57181383442468)) (lf 123151745122311))) (node (node (node (lf 1138699) (lf 1008911876090232843) (lf 1138699) (lf 1138699)) (node (lf 56628540137507) (lf 1008911876090232886) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336164282380) (lf 134703463465030) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007251) (lf 7453340380972290916390) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1053965465221333003) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 765703198936973320) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 32437673631771) (lf 8855392004271011168284) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 8855491120846208843872) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 7453223273088327909388) (lf 123710025195679) (lf 123710025195679)) (lf 3277145)) (node (node (lf 12819095703) (lf 1117019159478976556) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 134702523662358) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 6272613645666841002010) (lf 127008828350631) (lf 127008828350631)) (lf 98961147199499)))) (node (node (node (node (lf 1204357) (lf 102263909990454) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 8633941016587685855284) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 1103489671583268896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 7969903251635556663322) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 128649974611979) (lf 79174300680324) (lf 79174300680324)) (node (lf 32438747504683) (lf 1035947767908483126) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412365) (lf 1103500669518282826) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 909820590197129258) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465157) (lf 1080990361923141643) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 1117015860944044108) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 111063023042568) (lf 66526963769429) (lf 66526963769429)) (lf 3326235)) (node (node (lf 8043492070650799079562) (lf 1026919677798285356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864795044787683484) (lf 134701985955848) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123709622460577) (lf 7969930265536739541004) (lf 123709622460577) (lf 123709622460577)) (lf 837755301926486044))) (node (node (node (lf 1409359877) (lf 128652189450294) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 8265123228703135580212) (lf 2886000675) (lf 2886000675)) (node (lf 13960265924) (lf 1103500666968145956) (lf 13960265924) (lf 13960265924)) (node (lf 1974447) (lf 8191264183819008819232) (lf 1974447) (lf 1974447))) (node (node (lf 1302667) (lf 1035944469373550603) (lf 1302667) (lf 1302667)) (node (lf 1053944579064422538) (lf 1080992560946430006) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1080987069898670224) (lf 855760899175186440) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1941693) (lf 936857586492899398) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 1035913683047645212) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 9150593983432754987092) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033282596890) (lf 6124985642184786214924) (lf 50033282596890) (lf 50033282596890)) (lf 3260715)) (node (node (lf 88521223348365) (lf 1116994970222805036) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 1103475376589717516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 7453250299084138692628) (lf 15369789635) (lf 15369789635)) (lf 9328574508))) (node (node (node (lf 73735) (lf 1035930175722176523) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8855473082258443518004) (lf 29140078338053) (lf 29140078338053)) (node (lf 129207314768067) (lf 134701583761450) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177905) (lf 828759099599880230) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473609) (lf 1080983766665396314) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 9150611983537613340730) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 855768595756695560) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 936859780147445834) (lf 3318163) (lf 3318163))) (node (node (lf 14564139159) (lf 1035913683047727132) (lf 14564139159) (lf 14564139159)) (node (lf 531454995955236886) (lf 9150612001129799385178) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101304989) (lf 6493947545257412608012) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 4228112411) (lf 1008926169741606956) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1103486372243030036) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 7010555464011580047382) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 125353654517804))) (node (node (node (lf 614411) (lf 1035933476472012864) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 1116998268757737526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 134705074077790) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 8191264187117543702566) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 1117015860944044039) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 8634103152771341254720) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973368855) (lf 909818389160312840) (lf 5973368855) (lf 5973368855)) (lf 3244303)) (node (node (lf 50031738707987) (lf 8486511165991677591580) (lf 50031738707987) (lf 50031738707987)) (node (lf 32438948806682) (lf 9150621013826612281444) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967070879) (lf 828755799320117260) (lf 14967070879) (lf 14967070879)) (lf 3318163)) (node (node (lf 1318945) (lf 98961147215924) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1103496267982045206) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 7969714100451206758426) (lf 135805189808295) (lf 135805189808295)) (lf 954862086377865268))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285323) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 1035926877187260468) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128261) (lf 1103473178505953306) (lf 46734412128261) (lf 46734412128261)) (node (lf 66528037642341) (lf 7453250302382673575962) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 1080969473014235200) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 128649974612022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 1103503967247908926) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 792726999885283370) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1035953267949748324) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 9150639008433912496192) (lf 16174686383) (lf 16174686383)) (node (lf 5973270551) (lf 101166478606344) (lf 5973270551) (lf 5973270551)) (lf 3195157)) (node (node (lf 87421711769747) (lf 8855464061865049227292) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 9150639029324633423974) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 792710507210866700) (lf 53332689952801) (lf 53332689952801)) (lf 3252619))) (node (node (node (lf 1335431) (lf 116557292929078) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 1035926877187440692) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912860231) (lf 1103503965234642976) (lf 6912860231) (lf 6912860231)) (node (lf 16175177963) (lf 7453232291282698944544) (lf 16175177963) (lf 16175177963))) (node (node (lf 385041) (lf 136348770959436) (lf 385041) (lf 385041)) (node (lf 32438747488291) (lf 1035951066443415606) (lf 32438747488291) (lf 32438747488291)) (node (lf 12396644407632502292496) (lf 1103503968992739416) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528373178456) (lf 7453367408067613327408) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10182981046450943836164) (lf 1117019160754192486) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 1117019159478976588) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 891820483057057800) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 18143888236557) (lf 105557411676204) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 134703730999304) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013430876934635680) (lf 7453178241490100633620) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 1008892087766876188))) (node (node (node (lf 4630618117) (lf 136348502523958) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 9150566944242804670516) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1103486373450989606) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925295) (lf 765702103586127908) (lf 1925295) (lf 1925295))) (node (node (lf 1695879) (lf 1080980466318344203) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 8265096210403906191418) (lf 24741897609229) (lf 24741897609229)) (node (lf 680003) (lf 720658405899026440) (lf 680003) (lf 680003)) (node (lf 16577716415) (lf 972888582535184458) (lf 16577716415) (lf 16577716415))) (node (node (lf 7822230220957683957892) (lf 7822230220953321111580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 8634112170965712289876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 8117288054694580748428) (lf 123151745384492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738289045536) (lf 1103492968776024076) (lf 35738289045536) (lf 35738289045536)) (node (lf 15772442819) (lf 7674755343157132083220) (lf 15772442819) (lf 15772442819)) (lf 5100634123))) (node (node (node (lf 1368199) (lf 1116994971229945914) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 954865381221548086) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 1103492971191943216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 891813892429758502) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1026943869403299936) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 1026926274868248640) (lf 1450159) (lf 1450159)) (node (lf 48384216432660) (lf 909815090625380360) (lf 48384216432660) (lf 48384216432660)) (lf 3260681)) (node (node (lf 101165808402580) (lf 9150449837458353291292) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 6272613637970259607564) (lf 53332690034767) (lf 53332690034767)) (lf 3162443)) (node (node (lf 10805829787) (lf 1035951066443415596) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 1103503964429336596) (lf 5570617411) (lf 5570617411)) (node (lf 57731273482279) (lf 936849887629803542) (lf 57731273482279) (lf 57731273482279)) (lf 131950724382764)))) (node (node (node (node (lf 286731) (lf 1053941275965161483) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 8264979113515059462196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940565910645915652) (lf 1103503964831989786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 855785094605422618) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1116998270033264704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 1008922871206674486) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 1103503967650562116) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 101166479114282) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1080989264223535204) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1035944469373550668) (lf 16174686353) (lf 16174686353)) (node (lf 531476438982475846) (lf 999892582073188360) (lf 531476438982475846) (lf 531476438982475846)) (lf 3277079)) (node (node (lf 120407060603027) (lf 9150620974244193681436) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 134700106678280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332622835744) (lf 936849886958714892) (lf 53332622835744) (lf 53332622835744)) (lf 126452897726475))) (node (node (node (lf 1597579) (lf 123154362794038) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 8043735278220454035508) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1103478676735262756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175161575) (lf 891813892027105312) (lf 16175161575) (lf 16175161575))) (node (node (lf 647215) (lf 1008922871206674443) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1035953265466703926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 693631310173929480) (lf 15101206735) (lf 15101206735)) (node (lf 136905708437720) (lf 909823888732012592) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14295408787) (lf 1117021359509012586) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 8412697198885266473044) (lf 1482805) (lf 1482805)) (node (lf 2040025) (lf 936859778536783880) (lf 2040025) (lf 2040025)) (lf 3211559)) (node (node (lf 17594132414476) (lf 123151745204268) (lf 17594132414476) (lf 17594132414476)) (node (lf 11732417495893935505438) (lf 16442523656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 7305631310497920057364) (lf 7181492323) (lf 7181492323)) (lf 1053928084040663068))) (node (node (node (lf 10000375941) (lf 102263910137914) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 8855446060660679245876) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1103500667102363686) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 101166076461092) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 1117009265149542484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741830492172) (lf 9150566947541339553850) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916739) (lf 909809593067159560) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 122058139566174) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 8633886960198017777692) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 9150639019429028773972) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253801626) (lf 7969660049559096819724) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 8117414157133615890572) (lf 136347495530540) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691323553) (lf 1103464382010146836) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264549) (lf 7453178242589612261398) (lf 57731139264549) (lf 57731139264549)) (lf 116557561364524))) (node (node (node (lf 1188959098322862084) (lf 954868683179196480) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 1080966172666970166) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 134701986414640) (lf 44535388872717) (lf 44535388872717)) (node (lf 64877763379250) (lf 999900283486847014) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14027071633) (lf 1035951066443415563) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 8412670166292385923136) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 891802890870751240) (lf 121510330671253) (lf 121510330671253)) (lf 3195149)) (node (node (lf 118759605141654) (lf 8265096193911231774748) (lf 118759605141654) (lf 118759605141654)) (node (lf 2039993) (lf 8634112177562782056544) (lf 2039993) (lf 2039993)) (node (lf 6376087631) (lf 7674566187574735667212) (lf 6376087631) (lf 6376087631)) (lf 3211601)) (node (node (lf 10671579287) (lf 1035953265466703916) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1103473178237517846) (lf 13624713411) (lf 13624713411)) (node (lf 531481387455791142) (lf 7453340372176197894166) (lf 531481387455791142) (lf 531481387455791142)) (lf 98965375074356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672695062580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 864790089602433076) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674949) (lf 1103478676466827296) (lf 15369674949) (lf 15369674949)) (node (lf 7181254698) (lf 101165405372442) (lf 7181254698) (lf 7181254698))) (node (node (lf 81000834017453136398098442) (lf 125351037075467) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12349472934) (lf 1080980466318344246) (lf 12349472934) (lf 12349472934)) (node (lf 1695943) (lf 1103503967784779846) (lf 1695943) (lf 1695943)) (node (lf 974951) (lf 7674755355251759988778) (lf 974951) (lf 974951))) (node (node (lf 29139004465171) (lf 1117018061242564708) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 1026943867054456908) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 909823886718533640) (lf 6510288981) (lf 6510288981)) (lf 3244315)) (node (node (lf 120409073901723) (lf 864790088797028396) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559221) (lf 134701180551176) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 7453376395475658784780) (lf 123710025179345) (lf 123710025179345)) (lf 810733704162213916))) (node (node (node (lf 7158066364012550996100) (lf 125353654517814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 8634031088580233429044) (lf 2617548835) (lf 2617548835)) (node (lf 14564335813) (lf 1103490771363348516) (lf 14564335813) (lf 14564335813)) (node (lf 1974503) (lf 7453376406470775062560) (lf 1974503) (lf 1974503))) (node (node (lf 1302673) (lf 1026937269984591883) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 1053968763756265526) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101206673) (lf 765688905285599240) (lf 15101206673) (lf 15101206673)) (node (lf 2007261) (lf 104465953521726) (lf 2007261) (lf 2007261))) (node (node (lf 12147990677) (lf 1117024657037197323) (lf 12147990677) (lf 12147990677)) (node (lf 29140413874196) (lf 8486511196778003169364) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083914) (lf 5682263784414951669772) (lf 51683154083914) (lf 51683154083914)) (lf 3162411)) (node (node (lf 88521223397517) (lf 131948911968300) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 1103469879031496716) (lf 12953575583) (lf 12953575583)) (node (lf 7181459491) (lf 7453223277486374420500) (lf 7181459491) (lf 7181459491)) (lf 1116978477548142603))) (node (node (node (lf 13221666949) (lf 981886982677020730) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8855464075059188760628) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 134702523826218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7583957040) (lf 8191264186018032074788) (lf 7583957040) (lf 7583957040))) (node (node (lf 3288473613) (lf 1035947767908483083) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150593969139103825978) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 765696601867108360) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3252619) (lf 7674755366246876266558) (lf 3252619) (lf 3252619))) (node (node (lf 14563860629) (lf 954848888547098652) (lf 14563860629) (lf 14563860629)) (node (lf 65424633159703) (lf 9150593986731289870426) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 7453160222693544607756) (lf 14832853205) (lf 14832853205)) (lf 3195205)) (node (node (lf 4228128799) (lf 1053958868151468076) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 1103475377126588436) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 55531914428452) (lf 7453232285785140805654) (lf 55531914428452) (lf 55531914428452)) (lf 123151745122315))) (node (node (node (lf 106507) (lf 1026926277217255488) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 1026926274868150326) (lf 56628540203047) (lf 56628540203047)) (node (lf 43985633050636) (lf 134703731900490) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007219) (lf 7969885243834116915238) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1053965467436007520) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 9150566950839874437184) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 792724797103849480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 50029859676187) (lf 9150539909450900865052) (lf 50029859676187) (lf 50029859676187)) (node (lf 34088820293674) (lf 9150639026026098540640) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321423) (lf 738667311682322444) (lf 15101321423) (lf 15101321423)) (lf 3162463)) (node (node (lf 14966579351) (lf 1117021358502264876) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1103486372377247766) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 828750302701420570) (lf 16577781959) (lf 16577781959)) (lf 98965375254580)))) (node (node (node (node (lf 1335429) (lf 105562176487478) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 9150449850652492824628) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 1103490771094913056) (lf 1630279) (lf 1630279)) (node (lf 15772442827) (lf 8191264180520473935898) (lf 15772442827) (lf 15772442827))) (node (node (lf 85771571798154) (lf 128652189450316) (lf 85771571798154) (lf 85771571798154)) (node (lf 58827026571307) (lf 1053962166686400566) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434573) (lf 134703731245130) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 909828291610361904) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509573) (lf 1080990363735162982) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959873587) (lf 1035953265466703948) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297300) (lf 118759604551688) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3178785)) (node (node (lf 8043618171440365453450) (lf 1035926877187244076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 16443179016) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 5903633724897170210836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 864776899690758172))) (node (node (node (lf 2483101701) (lf 131950455947318) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 8412697181293080428596) (lf 3422871587) (lf 3422871587)) (node (lf 14497136836) (lf 1103503965503078436) (lf 14497136836) (lf 14497136836)) (node (lf 1925351) (lf 828753601907441700) (lf 1925351) (lf 1925351))) (node (node (lf 1433739) (lf 1035944471856726100) (lf 1433739) (lf 1433739)) (node (lf 1053944578863022218) (lf 1117021358502264886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 891789696731021320) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 972886383511928902) (lf 1810621) (lf 1810621))) (node (node (lf 14295670933) (lf 1053928081825562652) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 8486529211176512684116) (lf 101716973625493) (lf 101716973625493)) (node (lf 423388398255423514) (lf 6272559594774731063308) (lf 423388398255423514) (lf 423388398255423514)) (lf 3309867)) (node (node (lf 121506840682645) (lf 1026926274868150316) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1103478675124649996) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 7453277320681902964756) (lf 15369789603) (lf 15369789603)) (lf 102263909990444))) (node (node (node (lf 188423) (lf 1035930178205564986) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 9150620987438333214772) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 134702523875376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16174948529) (lf 7010555472807673069606) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8855473085556978401338) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 891797393312530440) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 972888577166475338) (lf 3326211) (lf 3326211))) (node (node (lf 12416458901) (lf 1053928081825644572) (lf 12416458901) (lf 12416458901)) (node (lf 12953526453) (lf 8855473103149164445786) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 828747003226963980) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 6375596059) (lf 1026940568519524396) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1103489670777962516) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 7453277321781414592534) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 126453166161964))) (node (node (node (lf 1155211) (lf 1035933476740448320) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 116553870311478) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 16443179112) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 909818391173873702) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 1117015861950873696) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 8855464081656258527296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376071239) (lf 936839987327189000) (lf 6376071239) (lf 6376071239)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 8634085118581622439964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 8855491123045232099428) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 7453250294686092181516) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211625)) (node (node (lf 35736342749213) (lf 954862082686631988) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 1103500666028621846) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 828752501724708890) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981883680853491723))))) (node (node (node (node (node (lf 286725) (lf 1026919680415924276) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 1053941275965177908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042021381) (lf 134702523695130) (lf 55531042021381) (lf 55531042021381)) (node (lf 1621357445551800420) (lf 828759098794573850) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42334217707533) (lf 1116998268757737479) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879637157) (lf 131948912148534) (lf 11879637157) (lf 11879637157)) (node (lf 14027448519) (lf 134702925938750) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 855785095679164458) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1053967664244621323) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 9150666030031676768320) (lf 132504104607919) (lf 132504104607919)) (node (lf 5570617367) (lf 855777391849848840) (lf 5570617367) (lf 5570617367)) (lf 3227925)) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 9150666050922397696102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287299617) (lf 855785093665898508) (lf 53332287299617) (lf 53332287299617)) (lf 3187075))) (node (node (node (lf 1597575) (lf 116553870131211) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 1053941275965358132) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 134700912672800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726117) (lf 7674593220167616217120) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 981901276328181844) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 1053965465221333046) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396716465226540220432) (lf 134704670769240) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121139304) (lf 7453376415266868084784) (lf 8121139304) (lf 8121139304))) (node (node (lf 10182981059645083369476) (lf 1080992560946429963) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 1117021358502264908) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 909834881834975240) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 15944730714125) (lf 5100716076) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 134704133701640) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 7674539170375017906196) (lf 1859683) (lf 1859683)) (lf 1026906486276390940))) (node (node (node (lf 2483200005) (lf 136347495350283) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 8412724202890844700724) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1103489671985922086) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892559) (lf 7453277329477995986980) (lf 1892559) (lf 1892559))) (node (node (lf 1433759) (lf 1080980468130512980) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 8412670162993851039802) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 747680004065902600) (lf 6107586627) (lf 6107586627)) (node (lf 1827007) (lf 999910180299456586) (lf 1827007) (lf 1827007))) (node (node (lf 1237015) (lf 8264952078723155656732) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 8855473099850629562452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 120410684874907) (lf 7305577262904345001996) (lf 120410684874907) (lf 120410684874907)) (lf 3162431)) (node (node (lf 8117414157133615939732) (lf 125351037075500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362469408) (lf 1103496267310956556) (lf 4362469408) (lf 4362469408)) (node (lf 8634112179769926238370) (lf 8191264177221939052564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9328754732))) (node (node (node (lf 1630343) (lf 1116994970222805003) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 981886979388424246) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921925) (lf 1103496269726875696) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1026943867054456843) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1053947873035124800) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 747687700647411720) (lf 119311307530437) (lf 119311307530437)) (lf 3293449)) (node (node (lf 118757994446996) (lf 1035913683047907356) (lf 118757994446996) (lf 118757994446996)) (node (lf 1581241) (lf 8634103170363527299168) (lf 1581241) (lf 1581241)) (node (lf 53332690034719) (lf 6493974566855176880140) (lf 53332690034719) (lf 53332690034719)) (lf 3244363)) (node (node (lf 10805829783) (lf 1053965465221333036) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 134700107366420) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 972878684648833046) (lf 57731273252903) (lf 57731273252903)) (lf 136347495268363)))) (node (node (node (node (lf 548875) (lf 1053941278180196404) (lf 548875) (lf 548875)) (node (lf 10625756967207516209168) (lf 8412553066105004310580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14295802051) (lf 134700510019610) (lf 14295802051) (lf 14295802051)) (node (lf 58830516477995) (lf 909828290133966874) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 116557561364556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 1026937269984591926) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 134703328591940) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1117018059967332359) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1080980466318344268) (lf 132504104607889) (lf 132504104607889)) (node (lf 531476438982475798) (lf 101166881308680) (lf 531476438982475798) (lf 531476438982475798)) (lf 3293463)) (node (node (lf 120409073885339) (lf 9150638988642703196188) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 134700240912392) (lf 12953559227) (lf 12953559227)) (node (lf 53332220182560) (lf 972878683977744396) (lf 53332220182560) (lf 53332220182560)) (lf 136348770959367))) (node (node (node (lf 1335443) (lf 123151745204235) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 8265096207105371308084) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027382981) (lf 134702523777060) (lf 14027382981) (lf 14027382981)) (node (lf 1974507) (lf 909828290536620064) (lf 1974507) (lf 1974507))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 1053967664244621366) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174948559) (lf 720652908340805640) (lf 16174948559) (lf 16174948559)) (node (lf 136905708437688) (lf 891817192172601406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626131) (lf 1117021358502264843) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 8855419056655101018196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 972888576092618760) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 15944663597068) (lf 125351036895276) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732412989545260630046) (lf 1103463281961631756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 7453205263087864905748) (lf 6913024067) (lf 6913024067)) (lf 1080949681804935196))) (node (node (node (lf 11074117765) (lf 954865384644313146) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 9150593965840568942644) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1103503965637296166) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454063665) (lf 7453340379872779288612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 1008926169741606923) (lf 1187857) (lf 1187857)) (node (lf 26391299260428) (lf 8412724206189379584058) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916691) (lf 720660604922314760) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7453367415764194721854) (lf 3195139) (lf 3195139))) (node (node (lf 86871553228934) (lf 8855247889082935050268) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 9150666041026793046100) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 8191020978444014092300) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 1302559) (lf 1008922871206674476) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1103469879568367636) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 7453205264187376533526) (lf 57731139018789) (lf 57731139018789)) (lf 119852807585803))) (node (node (node (lf 145136138895364) (lf 954868683447631936) (lf 145136138895364) (lf 145136138895364)) (node (lf 1026919682161262724) (lf 1116994970222805046) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43985633099844) (lf 134702926594110) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023669) (lf 101166210678822) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 1035951068926492768) (lf 14027202705) (lf 14027202705)) (node (lf 1433767) (lf 8486457142587358347328) (lf 1433767) (lf 1433767)) (node (lf 9003002018649834406084) (lf 909817289648668680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 118759605141652) (lf 8412670146501176623132) (lf 118759605141652) (lf 118759605141652)) (node (lf 1531963) (lf 8855473106447699329120) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 7969714092754625363980) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244369)) (node (node (lf 12819095707) (lf 1117018059967332396) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1103475377260806166) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7674755344256643710998) (lf 15504007367) (lf 15504007367)) (lf 837768496066019380)))) (node (node (node (node (lf 1106053) (lf 1116991671687872523) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 7822284277342989189172) (lf 12953329823) (lf 12953329823)) (node (lf 14295801989) (lf 134702523744288) (lf 14295801989) (lf 14295801989)) (node (lf 58830449360938) (lf 7453340374375221149722) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 86321394720901) (lf 126450682920971) (lf 86321394720901) (lf 86321394720901)) (node (lf 12349472932) (lf 1117009263874179126) (lf 12349472932) (lf 12349472932)) (node (lf 1827023) (lf 134703462809670) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 7969903260431649685546) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 1053968763756265483) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959857203) (lf 1053965465221333068) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 999895880608120840) (lf 8120901717) (lf 8120901717)) (lf 3277083)) (node (node (lf 120409073868947) (lf 954862082686615596) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559197) (lf 134701314785288) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 7969903243938975268876) (lf 123710025179297) (lf 123710025179297)) (lf 85770967105564))) (node (node (node (lf 1089541) (lf 126453166161974) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 118761216065732) (lf 1103492970386636836) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175128751) (lf 7969885240535582031904) (lf 16175128751) (lf 16175128751))) (node (node (lf 1433745) (lf 1026937272601968724) (lf 1433745) (lf 1433745)) (node (lf 837765199679471754) (lf 1080990361923141686) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174948497) (lf 792710503452475400) (lf 16174948497) (lf 16174948497)) (node (lf 2007229) (lf 909834889216999492) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 1117024658312331376) (lf 14295474325) (lf 14295474325)) (node (lf 3557064724) (lf 8634085149367948017748) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083866) (lf 5903624713299868942348) (lf 51683154083866) (lf 51683154083866)) (lf 3195179)) (node (node (lf 121506840682651) (lf 136347495350316) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325103) (lf 1103472078054785036) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 1116978478823964700))) (node (node (node (lf 13221798021) (lf 1008908580441292858) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 9150611980239078457396) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416439491) (lf 1103486373719425066) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129386946608) (lf 828755801064947750) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5435957261) (lf 1035947770391609434) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8486529196882861523002) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 792718200033984520) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7969930299621600002122) (lf 3260675) (lf 3260675))) (node (node (lf 12416458903) (lf 1008892084880850972) (lf 12416458903) (lf 12416458903)) (node (lf 531458844581576742) (lf 8486529214475047567450) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832853149) (lf 5903651734897633214476) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 6375612447) (lf 1080980466318344236) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 1103478675661520916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57181383196708) (lf 7969741119849947774998) (lf 57181383196708) (lf 57181383196708)) (lf 123154631229484))) (node (node (node (lf 221195) (lf 1026926274868150283) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 1053947873035026486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7674755353052736733222) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1080987064931844192) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834291348) (lf 101166210138120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293658) (lf 9150666047623862812768) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321375) (lf 828753600296828940) (lf 15101321375) (lf 15101321375)) (lf 3244383)) (node (node (lf 14966841503) (lf 1117024657037197356) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1103489670912180246) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 7453205266386399789082) (lf 16577781927) (lf 16577781927)) (lf 954862086109429812)))) (node (node (node (node (lf 1597573) (lf 105562444922934) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 954862082686812212) (lf 12953329821) (lf 12953329821)) (node (lf 5302181955) (lf 1103492970118201376) (lf 5302181955) (lf 5302181955)) (node (lf 15772442795) (lf 909811794104107034) (lf 15772442795) (lf 15772442795))) (node (node (lf 85771370446980) (lf 131950724382796) (lf 85771370446980) (lf 85771370446980)) (node (lf 32438613270563) (lf 1080983764853276726) (lf 32438613270563) (lf 32438613270563)) (node (lf 62128917192783) (lf 1103500669920936016) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 101166881767472) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 1117019159478976519) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 1080989262411497548) (lf 3691405347) (lf 3691405347)) (node (lf 15101272277) (lf 122058139484168) (lf 15101272277) (lf 15101272277)) (lf 3211553)) (node (node (lf 8043618172539877081226) (lf 1053941275965161516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 134702925594632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764448) (lf 7453160227091591118868) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 85771235721244))) (node (node (node (lf 4630585349) (lf 131948911968267) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 8486484157588052852788) (lf 6644097059) (lf 6644097059)) (node (lf 14497218758) (lf 134701181108260) (lf 14497218758) (lf 14497218758)) (node (lf 15772475599) (lf 7453232293481722200100) (lf 15772475599) (lf 15772475599))) (node (node (lf 1695883) (lf 1053958870097805396) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 1117024657037197366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 696403) (lf 909804095508938760) (lf 696403) (lf 696403)) (node (lf 134156258083004) (lf 999907981276201030) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 99516339626117) (lf 1080949679992438812) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 8634103163766457532500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 6493920523659648335884) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 103914654638221) (lf 1053947873035026476) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 134702523580428) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 909828289731313684) (lf 15772475619) (lf 15772475619)) (lf 105557411594251))) (node (node (node (lf 319495) (lf 1053944576715079738) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 8855491096656953032756) (lf 55528894275589) (lf 55528894275589)) (node (lf 1053955576127045770) (lf 1103486374122078256) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506990543024) (lf 7453277330577507614758) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288604689) (lf 1117012562409111563) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 9150620990736868098106) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547396) (lf 909811792090447880) (lf 48384216547396) (lf 48384216547396)) (lf 3178761)) (node (node (lf 14563942549) (lf 1080949679992520732) (lf 14563942549) (lf 14563942549)) (node (lf 12953526453) (lf 9150621008329054142554) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 7453178237092054122508) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3227975)) (node (node (lf 4228112407) (lf 1035947767908483116) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1103490770289606676) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 855785094336987158) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 128649974349835))) (node (node (node (lf 1269899) (lf 1053947873035026443) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 123151745384502) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 1103489673596534846) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 828759099868315690) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1117015860944044043) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 9150611986836148224064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7986733145) (lf 972868784883023880) (lf 7986733145) (lf 7986733145)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 9150639028225121796196) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 765688909446594572) (lf 1843297) (lf 1843297)) (lf 3309929)) (node (node (lf 53330676293663) (lf 981883680853508148) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412128323) (lf 1103503964563554326) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454243941) (lf 7453223280784909303834) (lf 62129454243941) (lf 62129454243941)) (lf 981883684142137396))))) (node (node (node (node (node (lf 548869) (lf 1035926879670681652) (lf 548869) (lf 548869)) (node (lf 10625756950164884652048) (lf 1080962874132054068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953868503918561476612) (lf 1103486372645683226) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068098150) (lf 7010555466210603302938) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 42333143932933) (lf 1116998269764829248) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508069) (lf 136347495530550) (lf 12416508069) (lf 12416508069)) (node (lf 14966989007) (lf 1103490773510832196) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 909828291207708714) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1053967666459263076) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 1008922871206674508) (lf 12953460881) (lf 12953460881)) (node (lf 7986733127) (lf 891806189405683720) (lf 7986733127) (lf 7986733127)) (lf 3162391)) (node (node (lf 120407194837147) (lf 8634112140179386712092) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 9150666053121420951658) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332622901328) (lf 882806691430170636) (lf 53332622901328) (lf 53332622901328)) (lf 3219847))) (node (node (node (lf 1204363) (lf 116557561364534) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 1080962874132234292) (lf 12953329809) (lf 12953329809)) (node (lf 15503777987) (lf 1103473179177041956) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 7453250305681208459296) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 1008922871206674439) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 1080987063388209206) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716473473078771728) (lf 134705073422430) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121139288) (lf 7674755358550294872112) (lf 8121139288) (lf 8121139288))) (node (node (lf 10537312403) (lf 1080992562758418538) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 1117024657037197388) (lf 12550824083) (lf 12550824083)) (node (lf 1843417) (lf 909835981346619400) (lf 1843417) (lf 1843417)) (lf 3309861)) (node (node (lf 18143888187405) (lf 116553870131244) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148511) (lf 134704670638088) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913040483) (lf 7969687075554907602964) (lf 6913040483) (lf 6913040483)) (lf 1035913683047514123))) (node (node (node (lf 4630683653) (lf 136348770959414) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 8486511179185817124916) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 1103490771497566246) (lf 58829040083011) (lf 58829040083011)) (node (lf 1892527) (lf 792723701350400036) (lf 1892527) (lf 1892527))) (node (node (lf 1695903) (lf 1117009264881107028) (lf 1695903) (lf 1695903)) (node (lf 26391299309604) (lf 8855392020763685584954) (lf 26391299309604) (lf 26391299309604)) (node (lf 6107586579) (lf 101165136265224) (lf 6107586579) (lf 6107586579)) (node (lf 16510599358) (lf 111063023288394) (lf 16510599358) (lf 16510599358))) (node (node (lf 3691175955) (lf 8412526031313100505116) (lf 3691175955) (lf 3691175955)) (node (lf 34638307680295) (lf 9150621005030519259220) (lf 34638307680295) (lf 34638307680295)) (node (lf 999920078253867210) (lf 7453151215494289850380) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211583)) (node (node (lf 8117414157133615939724) (lf 126450682921004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 1103500665357533196) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 909808495569223700) (lf 1876069) (lf 1876069)) (lf 116557292929068))) (node (node (node (lf 1188959098322862084) (lf 1116994971498381370) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056197) (lf 1008908577555300406) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921869) (lf 1103500667773452336) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 936849888703545382) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1026943869671735392) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 1116998268757835840) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 765702099425329160) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 972878685320429716) (lf 1053928081825824796) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 8855464099248444571744) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 828750301761896460) (lf 6510338127) (lf 6510338127)) (lf 3342667)) (node (node (lf 12819112095) (lf 1080987063388209196) (lf 12819112095) (lf 12819112095)) (node (lf 3615931174303144902723) (lf 1103469879702585366) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 56631493189671) (lf 999900282413105174) (lf 56631493189671) (lf 56631493189671)) (lf 136348770959404)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 8633913994989921583156) (lf 10805829789) (lf 10805829789)) (node (lf 15369543875) (lf 1103472079396962336) (lf 15369543875) (lf 15369543875)) (node (lf 7181451338) (lf 936849887898239002) (lf 7181451338) (lf 7181451338))) (node (node (lf 81000833945388945089052676) (lf 119856096297036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11812520100) (lf 1035944469373550646) (lf 11812520100) (lf 11812520100)) (node (lf 1695947) (lf 1103496271203270726) (lf 1695947) (lf 1695947)) (node (lf 991351) (lf 7453367404769078444074) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 1117018060974129252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880016) (lf 1117009263874179148) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 531473140044840982) (lf 855780690384781320) (lf 531473140044840982) (lf 531473140044840982)) (lf 3162395)) (node (node (lf 102815008776339) (lf 9150666010240467468316) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 134700509380616) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 101164465848332) (lf 123710025212113) (lf 123710025212113)) (lf 136348502523915))) (node (node (node (lf 1597587) (lf 123154631229494) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 8412670159695316156468) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564253893) (lf 1103486373316771876) (lf 14564253893) (lf 14564253893)) (node (lf 16175161551) (lf 7305766425083811184672) (lf 16175161551) (lf 16175161551))) (node (node (lf 1187979) (lf 1026937269984591879) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 1080989262411497526) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 738667307118723080) (lf 132506252353743) (lf 132506252353743)) (node (lf 1121531563521802424) (lf 909831590682116158) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670547) (lf 1117021359777448042) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179428) (lf 9150566961834990714964) (lf 3557179428) (lf 3557179428)) (node (lf 52232909840411) (lf 999910174259494920) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 17594132365324) (lf 126450682740780) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953575611) (lf 1103464381473275916) (lf 12953575611) (lf 12953575611)) (node (lf 6913024035) (lf 7674566191972782178324) (lf 6913024035) (lf 6913024035)) (lf 1116978477548142599))) (node (node (node (lf 13221601413) (lf 954865384912748602) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 8486529193584326639668) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 134701315325990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584153680) (lf 7453367401470543560740) (lf 7584153680) (lf 7584153680))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8486511182484352008250) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 738675003700232200) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 7453376422963449479230) (lf 3219847) (lf 3219847))) (node (node (lf 10805764245) (lf 9150395794262824747036) (lf 10805764245) (lf 10805764245)) (node (lf 65425170161703) (lf 8412724223781565628506) (lf 65425170161703) (lf 65425170161703)) (node (lf 999919527894007962) (lf 666609717644263436) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 2214846491) (lf 1026937269984591916) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 1103472078591655956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57181383442500) (lf 7453223278585886048278) (lf 57181383442500) (lf 57181383442500)) (lf 119856096297004))) (node (node (node (lf 145136608681990) (lf 981890281211904064) (lf 145136608681990) (lf 145136608681990)) (node (lf 1368103) (lf 954868679756480566) (lf 1368103) (lf 1368103)) (node (lf 43985633099788) (lf 134703329247300) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007267) (lf 7305766428382346068006) (lf 2007267) (lf 2007267))) (node (node (lf 936845490254913676) (lf 1053965467167572064) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1564847) (lf 8855392024062220468288) (lf 1564847) (lf 1564847)) (node (lf 9003002018649834406036) (lf 999889283538255880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260685)) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 9150621011627589025888) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 828752500785184780) (lf 15101321435) (lf 15101321435)) (lf 3342673)) (node (node (lf 14966579355) (lf 1080990361923141676) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1103478675795738646) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 972859989864153110) (lf 15504007335) (lf 15504007335)) (lf 864790093830291508)))) (node (node (node (node (lf 1138821) (lf 1116991672963498036) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 8412580087702768582708) (lf 15100813471) (lf 15100813471)) (node (lf 15369543813) (lf 1103486373048336416) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 7674755346455666966554) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 126453166161996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 1026940568519524406) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1103496271471706186) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 8191264189316566958122) (lf 974903) (lf 974903))) (node (node (lf 46732801122323) (lf 1053968765970890854) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 1080987063388209228) (lf 3557187619) (lf 3557187619)) (node (lf 8120967257) (lf 108863999754248) (lf 8120967257) (lf 8120967257)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 1008905279020367916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 134701583253512) (lf 12685058205) (lf 12685058205)) (node (lf 123710025113761) (lf 909804097522712588) (lf 123710025113761) (lf 123710025113761)) (lf 85771235541020))) (node (node (node (lf 872488965) (lf 128651921014838) (lf 872488965) (lf 872488965)) (node (lf 6644080675) (lf 9150539922645040398388) (lf 6644080675) (lf 6644080675)) (node (lf 118761216065732) (lf 1103496268921569316) (lf 118761216065732) (lf 118761216065732)) (node (lf 1974479) (lf 7674755349754201849888) (lf 1974479) (lf 1974479))) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 1053937981793255562) (lf 1117019159478976566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 101164465094664) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941725) (lf 936856486981271620) (lf 1941725) (lf 1941725))) (node (node (lf 12147925125) (lf 1026906483658686492) (lf 12147925125) (lf 12147925125)) (node (lf 103915996995749) (lf 8855446078252865290324) (lf 103915996995749) (lf 103915996995749)) (node (lf 51683154018330) (lf 6051198665889813790732) (lf 51683154018330) (lf 51683154018330)) (lf 3244331)) (node (node (lf 86322065875085) (lf 1008908577555300396) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 1103473177566429196) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 7453232284685629177876) (lf 15772459235) (lf 15772459235)) (lf 98965375057964))) (node (node (node (lf 1105927) (lf 1026922978950807610) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 8634112153373526245428) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 1103496269324222506) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177937) (lf 7453250308979743342630) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731785) (lf 1053962168901124186) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8855464078357723643962) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 101165404733448) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 8191291228506517274698) (lf 3293443) (lf 3293443))) (node (node (lf 14563942551) (lf 1026906483658768412) (lf 14563942551) (lf 14563942551)) (node (lf 531458844581576726) (lf 8855464095949909688410) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101305045) (lf 6272586616372495335436) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 2080595991) (lf 1117009263874179116) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 134702523645972) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820260036) (lf 7453250300183650320406) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 125351036813323))) (node (node (node (lf 352267) (lf 1026926277485690944) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 1080969471201902646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 134704671424600) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7969903258232626429990) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1080987065200279648) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 8486529200181396406336) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973368903) (lf 855775192826560520) (lf 5973368903) (lf 5973368903)) (lf 3211535)) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820228122) (lf 8634112179761805312100) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967070927) (lf 7453232280287582666764) (lf 14967070927) (lf 14967070927)) (lf 3277151)) (node (node (lf 8191210140627843104918) (lf 864790088797044788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1103490770423824406) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 7674566195271317061658) (lf 15503777959) (lf 15503777959)) (lf 954862082686615563)))) (node (node (node (node (lf 1138823) (lf 9328754742) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 1008905279020564532) (lf 15100813469) (lf 15100813469)) (node (lf 56630151012419) (lf 1103496268653133856) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772246187) (lf 7453223284083444187168) (lf 15772246187) (lf 15772246187))) (node (node (lf 139275) (lf 136347495530503) (lf 139275) (lf 139275)) (node (lf 58826892337187) (lf 1117012562409111606) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192781) (lf 1103503968455868496) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7305766433879904206896) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 1117019160485757030) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550840499) (lf 1117018059967332428) (lf 12550840499) (lf 12550840499)) (node (lf 15101272277) (lf 891817184522125320) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 1286173) (lf 1080962874132037676) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 134703328296968) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714698912) (lf 6272586620770541846548) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 954848892238331932))) (node (node (node (lf 1409392645) (lf 131950724382774) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 8634058110177997701172) (lf 11208532131) (lf 11208532131)) (node (lf 14497218756) (lf 1103478676869480486) (lf 14497218756) (lf 14497218756)) (node (lf 15772475567) (lf 828755800930730020) (lf 15772475567) (lf 15772475567))) (node (node (lf 1302663) (lf 1053958870366240852) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 9150449853951027707962) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 999876089398525960) (lf 6107603027) (lf 6107603027)) (node (lf 2023647) (lf 108864000032838) (lf 2023647) (lf 2023647))) (node (node (lf 117108525670533) (lf 1116978477548273692) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8855464092651374805076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066955) (lf 828743704692031500) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 121506840682637) (lf 1116998268757737516) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362584112) (lf 1103486371706159116) (lf 4362584112) (lf 4362584112)) (node (lf 15504007363) (lf 972878684514615316) (lf 15504007363) (lf 15504007363)) (lf 105562444922924))) (node (node (node (lf 581639) (lf 1080966174479351866) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 9150639001836842729524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053962173398212746) (lf 1103489672657010736) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1117012563684425818) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 9150639005135377612858) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 747685501624123400) (lf 48384216547348) (lf 48384216547348)) (lf 3211529)) (node (node (lf 14564139157) (lf 1116978477548355612) (lf 14564139157) (lf 14564139157)) (node (lf 1515701) (lf 9150639022727563657306) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 6375596055) (lf 1117012562409111596) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1103492969312894996) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820014244) (lf 891813891356016662) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 128652189450284))) (node (node (node (lf 1400971) (lf 1053947875249963072) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 125351037075510) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 1103490773108179006) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7010555475006696325162) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 8855473088855513284672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376071191) (lf 999890383049900040) (lf 6376071191) (lf 6376071191)) (lf 3326223)) (node (node (lf 85232590957989897477251082) (lf 8486529180390187106332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 9150666049822886068324) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 7010555458514021908492) (lf 53332690018385) (lf 53332690018385)) (lf 3342697)) (node (node (lf 35736342732817) (lf 1008905279020384308) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021443) (lf 134700241584150) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 828753601236353050) (lf 66527500755045) (lf 66527500755045)) (lf 1008905279020367883))))))
set_option maxRecDepth 524288 in
private def p37630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc009827b015a41861ec841f0bc211d482fcea520bb0194215505985b6017403a905920b70dbc11c82af0e6e1e0c3968f62a0b30b6c0ec8ffd9ffa375a82bc56b01593f267388ea11c2a3a346908d9100ba0b4c03a823901b200dc1608fc905553e7e7008e091aba380c02e82db00e60b047cf50558302414e7ea82ae9ffb3ff46844fd59faa1c527f2c07500ba0b6c1a68ddb1996375c6a980d906de08e401b82af1f933f2439b47319fca1cc2828c6bb079d1d2616d81d906de3d8c1d6872d0f061d226f0ce65069a37823b3c74f0ecd413e3c2870ea09b01cc06982c500820232825c7830f0e1c94396873f04c209dc2fe82fca09303cc0a45047805e1062822c0ff0065410e18a866aa0830794065503f806210627dbcfb7055d0ae603f82b8a07b14c4335503b80ba09da37dc6fb01593fa602e8fe8a073149c2d1503781da1214065503589823bfa819c0ed2063121c065502f8602032a816c303019540ae1de8204a053032c07280e90395409e3ac86dca04b016403350238dba3fda810c60d0cd53e2e7c580aca03f0b5c7b1501d81da406a2f3c5e70cd5406e03f82dd0195117e040845e80d7016405686f50f0a1b7403580051ec9118e0408462a03301bc7d7820aa02f00140335015869a3dca809c2af001e05ea808c6970cd5403e01b8090a01b3eb439b500b81b211f41a8500988ee01641f08424a00f0164212500581b212042f28350a0071da425246ff8dfe02b2800c39d04093c1e2c18f068da73eb43b6435180b21b4a1a4c351069219aa7ffc6f501593d967b282769f2b0d347ca4ffd81b23dca7fac0591fe93fee7d687409ff3035c7fbc05900dd3fd601d80669fe7035c1698f729fe301647c04fc580b23f127f7c3bd05fd3fb62c184a69f2b0b6c7b9c0591f2a1de43988275001e00147b94f9580b21b943868f949f173e2c13c4feb833e081a3a5c7810e953fa607b81d700ee0dbc1a6817b1fb63e343894f75802602b47ba86cc9fcf1de439d47558f061d523b0c74f0ec11d363a68fe58ef21c5a7f1c6f701593dde1b780ad1eee05ea783c0ad094e3c1c37a40698072016406b81a100d21c0c0904fe19f5e08127efc059019e02340348fdd9f5a1bb27edc0f702913f6626085610a692c6e5aa844916350aa603b82a89faf14440b24fd58f021ce2379c76f0e9e1bca7e9c08d1fa31cec3bc86f09f9f01ec0728fa29f9b3e3439b46fd8dfa02b27e5c31506613c863998f2105f53e7e11c8f9f1ec53f263c186e100cd3f1e1b283ce9f8b00f40354fc38bfe1a927e0c0e31f091c0e38187870dbd3efe18a83749f7b12240654fbb85e20a4a7aec0b301723d727dcc315065d3ede0568f750e693ed63c287329f670eec17f4fb18f061cb27d7c71f1f5b1e0c3704fab80ba3ea601c80668dd71e1c3754f619ec20bf27d3c6f50e6602b40bb82ae9f4b039c7d1c04d012d3e8603b805d04723e5c7cfc2ab0e563e763c387349f173e2c3964f8780ba3e5a3aec1cf034602b404786f50f0a1ba236cc9391292096c4bf46cb8e521cc436586d90dba1d7c7c346f98df202b2369c0ad0dea1be436586d30dba1d747c3cf8700d53e6e3c1875c9f331ca47cbc23904ed3e56033800302913e4e04682fb0dd61e1c39f4f9181023e3e24180ca9f133e240564f8d8f061c227c5c7830df13e2637d8f1d02911d0e36c87429f0f001c2124f8580f606e47ae47078f0a1c1a367c05b0d9d3e0e02d803b01ae3e060338f5f815a3d7c36e4f7f8f021c527b7cf6f0e513df60eb81489ef71e143944f798f0e1c423acc7850eb13dde3888f758f0e1bda397c71b040d1b3e07b80ad0dea1bdc36586cf0e361c44103856102f91c2e38587810e5d3dce0a480671ee31c1c7b7c7850db93db638e8f6b8f0e1c0a78cc0811e313da636c87309ecf16a43074f658e6202b436c86fc833b01f40ce4f63847209d20cec10503393d86056873d1ebf1e1437a4f5d8096025a7adc07d03393d66124824b0d011ab634c868306ce1ab27abc17503513d5617883be9ea7145c3534f51897a137a7a7c6830d593d3612280329e97086c09a81c49e93130429a4f47828a05927a1c38f1e853d1610083c09e870d7c7a0c687063e04ec19f4f3f81d60f5a355c6830d553cf611285a29e770e141c38325056d0c16186830501953ce6016802f0b893cde12782e9056d3cd61ca86bc9e670b9c15a4f3185ca0ada797c6850bae1adc2764f2d897a1372795c24304820e22794c385071201fc12082e7056d3c9e2488f109e4b0ebc1c24f0587e23c12791c68906b60e4c19e4b219e462c842fe860316452c8659385ff16413c8e58f8b1d0c022c6a790c7850e793c7e05980b70af51d163c287449e3b1e043854f1b871e0c7c19e4245848609143404f19891a118a78bc65d05c63c5624a80ca9e27121c788c1e90af51dce3c287729e1f02c405f822e9e1b1a0c34c86ae9e1703141174f0981d20c3a783c7850ed13c16040848b08b5163e2c786bc9e071a2413485de9e0302041f5848308b53bfe224853285730ba415c4efd848e0ad277dc4490c253be622485389def17dc7714ef5895612cc0654ef3821a0662778c5170a2a2cda777c6910d4d3bb626584cd00653bae3538ee98cc60cba773c2f90ca93b9618d839d06e53b8e12382e505053b862b08edf898214ca76ec2f9058d) (ReplayFast.packedGroup 6 0x3992367c1db0d9d1cd602c87348e2f0b4438b4f9380e63e4a7b2c05d1ec93e2e02e8f8a8ebb03443ae4fa180f2402a7cbc2d320091b2e02f86ca9f0707447c14e7b85b239ea3a4c05d0e913df606d84a29ec711ec7f64f4b85aa3fba034c0f500d13d060398fde9e6f0744824478780ca40da3c2c1d11fe51e0e23c90068f0301cc807477f85ae3e82036c05900d905ee03a817a84eb017413a409180e60242155c077055505f603a817c830301d40c0442580be1092046c0730119114603c845082ff01d40bf427980ba09e20a4c05b0291113e03c844e811f01cc047409380e6024a3bec49f08d90abe03b82ae88a701e422942ad80ee0ab2368c7830da11c963c187248e0b1e0c38247798f0a3ffa364c7850d911d8e3c287628e9f1d3c3bf476f8e9e1dba3abc74f0ead1dde3bc877c8e4f1de439347718f021dda3a9c7810ee11c863c087208d9b1e1c36647238f0e1d4a36dc7870e45004e36d80128daf1b5c00946d58daa004a368c6d100251b3636680128d931b24009406781ae016403343a986de076416c83a89e67017480f4f3181ee016c7be4f278ab63d2a37ac1cf0de93c861c78f409e3701fc79b4efd80fe3cc277bc07f1e653bce2ca8f2688b7020422d409d80f602722ecc6850bb10d06344834086871a241a14ee380c63bda22ec08108b9118604084608507018c14142bd80fe0af215ac07f05690ade03f82b68e7f01fc77e42bb80fe0aea277c68709dd0536030814c812f01ec04b409b80f6026a2ebc6850bad177e34285de8bb71a142ed45dd8d0a177227ac68709e913c634384f089db1a1c27644f38d0e13ca19fc689067d0d163448344867b1a2419e46af8d061aba39dc07d1de5066603e8198832f01f40cb419b80fa066a399c6891e351ca60318ee2815b0bbc7de406f80de02b47388ea10e6638c470a8e8d1a421c3c6e081511d5d1c5e79082aa8e1f03740e7823900ea0b4c02e80f5034200e47d586dd0f0a1b24387872900261c5c37a473382aa3aba38bc17d1f2e3d8c2d684c506e21c2634a866a815b01bc056871705aa1cec3848e011aba380c6fa8073058208e439f470983b21c2402e87331a1235ec71380d9006e0ef40d180679fc2019a384c07505aa395c67c8e231aee0dbc06c81a3006e0b04384473b8386053c16a80770e76368c7008cdd1aba08e416082ab0dc31cdc3c186e11f4d1cee03b814f05aa07641b7873b04720abc39b878302aa3f4a3a3ccc1034a32f239dc0771aee36dc16080f5034a0ab47ea817a815b01bc05687179c123974740807503b20dbc16d8239055e1cec3bc87171d36055471486f502a236ea37ac07501ea06840bd40ad80de02b47018e571a1207640e18e27077a1bd46dc81511d0d1cd62c290188deb03640d08fe11f55070e0aa8e86815b01bc0e186f50e6633746fa80ad1b4605447064733847201dc16a81d906de3ea415787350f0e1d1c39981511f9238b2399c36f03b20b547e48dac8deb0b5467c8e011c4603640ec836f077a3f6c6db81511cc902b61de81d301b208e402e807705aa01ec7d586dd0dc21e143c186f50e661c7c3a080ad0556082c1028fef057e12740cf8dfd1f4a385a7d4c2d500ee08e41b782af0e6e1e0c370805d01ea39ec0d08ce301b23ea27edc1a10e2208120e1c07705aa01bc0e1823902aa053c7e987830e6e0abc1b78e0c9fa71b8468c8dbd1f4f03647d541c380de055473241c183861aec0e04fa380ba1cdc82587348e7f0aac39a87870e7e3c4a7cccf99034606846a34f999ad206946d64f1385aa03741de82fa9cf701dc0ec836f20a605ea38ac5831cf11c4603b87210e3a1e043c387390e22404a384cfd305591bc603a836f05b608e415787370f061c2413dc1d900ba0d347ed42778b2e3c4a037c27b0de239c47508e151d1a34846f58e7b01b208e403a82d300ba1c5413b8dc101b201740cf81b91c6201bc215c1d701b21b843c1871f1dc2081a04cc07b013109de07b80d9047201d4169805d00723eac36e87850d921ca47d3801304ee11d41ec841f1d9e01942154e7b81b208e403a82d300ba39ec0cf87159f320aac38a87369f3301ec15f8e4d009a0272215c05d00de10ac36e85e10f0a3e6273dc0f703ae01d402e817d0e261c563c186e100dd1bde03a90548de309ec3788e5d1cae33e47008dd305aa01dc1b781d901ee1c540c0817b033e1bdc71183bd1cf61cd43c38747075539ee06c805900ee0b54157872d000a039c73a80671cf61b8432687830e823fba37bc19f00ee0b54071872d1dbe036402c82d50ded1cb603b807b055e08d47d18e3c8def1cd43c386f720ad1c5606c805906de01dc16a87130e2a1e0c3c086e10e72405c15746f185b61bc46f0834d1b96376c6658dd700ea07641b78239055e1cdc39a87830f0e1b843a3872d1b9a3f261de83aa8e5b03640ad8fab1b391bc616d86f119ba38246e580d903ba3dca378c2db00ba01d482d81d905b63ff4740427b9f9209ec6f0872d1cba395c67c8e011aee0b5403b836f01b200dc16082ad0e761de4378808d034606947118f9f82b636da396c34d1fca372a13dcfc91f3e3f2403a81d904f6397472b8cf91ba635dc16a836f00b20b0415687370f061c247ed427b83b201d402e82db20b2344c7408ddb1b020dbc11c80f7019e00dc15787370e6a1e0c3c386d10e5a)) (q (ReplayFast.packedGroup 6 0x1b747bd87790d9241847c34dc781ae073c03d8ea31bb607c40a88dc71b753a962c282069b8f00e406b81cf00ea0b5c805902507761b746e380b520193a8e07b80751f6600f4751902305ae01747bd87791f0e11d423c85e10e2e3a927d9c2d70472017481286dd1ef61de43648f8708ea11e41ec8fb29d533a040ad8dbb00723aa2755cf1d0da93aa61e48ea91d553ece2f0905e9d53038c0f382d700f601b436e8f7b201a3e1c06090369b8f036c16b805d204a1b74806877901823aa2370c06f0dc2395c684805d05a603646e38db91f6638747494e8f88ea3dec02e903b0bc2108c748905d085a0f64747803d0d913ece0a88dd71c06075c03a8ed51f4f1de48114dc79c060e6c07a80391b8e389c0d08fa70dba1b7c8278f6b1db71bd40908ed9862a0dca6e3cdc71d26039c70180d900ea0b4c02e807b03ce05546eb81d71f4e1b743bc847505de032c03286c51d22120474b4dc781b2380c03a82d300ba371c71381cf1f4e1b743bc8ed588f61b1474b4dc781b2380c03a82d300ba01ec0718dc702aa375c0eb8fc89b8f407c23c80651d211b866e380e71f6601bc1cd86e119ba41b46d1872580960262370cdc701ce41947d987250dc2387602590128dc31b8470cc04d2025371e70c8fb300de371c66e8e170efe38726e3ce1901c63fac0668fb305a201bc39281cf1b8e05440af8ed50efe033405980b51db641ec39a4ed585a237b476a878506a60d2c76c90779fee1b747bd8f8709f2178c3354dc79b8e41da83dc3bb20f33fdc80686dc9b8f371c3bfc0cd016602d4168864d1fee1b743bf86e49fd705c46fa4e199f6601bc1cd906501ba41e466e8e1720da368c025815102be372c70c81d10b0a3fdc37180970e423faa83cd0651f661c9404c804b009a1b8283bc70f1b8541967d9823905a205c466e8df51fca056c0aa8dfd1b46372c02680391f4e03cc832506d84720b447d386dd1ef63ed413a82af20ab0c6c1ba46e19fca1b840d08db29b8f1c3c6e34fb388563802754c47b1f6607d475450378bca4154752472f8ef21cba80fc47b1f6607d474b50038ef2400a7d9c475206d373626d81228e4b01bc21581710e4a057c6968151203e332a392c1cf04720b4439280e7198234ac0d080f520da3732392c0dd1982068407a87251ffe33b27d1c1cf0e723e747bf87211fc605f410384750a5a158c2be8d2f03ea15ea6e2c4751b8611ec6e281f5206d373605980b501ba073c02e82d100ee0ee41dd82050e363e8c3bc477f8e863ecc806471787d241720b8c42b047201dc037839b0efe03640b88dcd0e2d41d60ad8d88a0df409401b8d88a01b08e47da8fdf855e38de1b683b89b9b05c43bf80d9085608e41688dcd02b6362416080371fbd37360b8877f0856373406c823900ba0b4403b815502c238dc1608d471aa6365407a80391f4e075c36e87791ef61b2423a8f8707b2140c727c5e120ba364a71bc23905a20aac39b8fad1ca1373611c82d11b1236f41608fa7201a0aaa0b8ce4f0efe10ac0378e371c5a3f9470f804d01b208e402e82d100ee05446e6906f1fee1b747da8171055d41ce71985e120b941be07b81d71fee1b74827877920de05f2838d0170e6d41be2b59068a0db0db47eac17b1faa0aba835c36d02f538de727877f1fca387c02680d9085608e402e82d100ee01bc6d680f51f4e00e436e86df1f6a3dac157900f02e3067c0b880970ef2039c71b847b20d31b1471c4e4f8efe10ac727806ea0cf091413650639ede3cca727ce4f009a418c0dc80e3012d418e8318e4f009a3f94071823905a236f407a8fa70072419636e86df1f6a3dac1578097033e403a831c3c903ce08e41688e510dba3ed4157836d20b70bbc1dc4e5181b23fda727cfe51c923f9407180d904720174168807702b605543708db31b9e067c07a8fa70072075c04b86dd0d921de400e804f1ef611d47278f8707b6178482e8e508dc308e416886e1057e36cc07a8fa700721b7436f8fb51ed60abc807cfb902411b8606c823905a2403c15586e11b654166242905c8e2f35a41608716a0af12c432e505585de414e24980ca8eff414c671472584720b4415f877f0e4a0aaa829c06f20a634627d1c47b1f45414e0aa8161199634b480fc4ff1f471b14697472584720b4439b87250e0a3f9c02e8077008a3e8c80f504b81c60262824cf330e163cc281bc2ef0195407e02286d704c2048c2d683ff0b9d3e7e1b683bb077110ae7cf8e2301ba33e42158d770582068c01b808d20333f6c376442b8856399280bcfad1fed402e0e781a10072019a215c0dd201636dc02581511ba63fdc215819f0139404e0738098885703dc0e786dd209e10ac0be500f846a00ec7ef500b80b203740e782d100ee068407a8039204a1b7436f86e3209e1de47b5872102fa048c10384bf200f158c2995005808208d47e8c08d1fa20aaa7cfcf9f1aee034c1608fa51b6e069401f808d0dda3eb48128cf88e2f0f0438b43ed87de0fb43404fff809a02627fec1db0ef13fbe8128f711e613e7e7328cf901b23f947cf8e3d009a038c0aa8dd31fde3fce0cf80969fdf00e407a81d7204a1b7436f87071ed605240908fed86260cba7f2c0d905a200ec15f82351fbf0aac39b8fdb9f5a40927e9c1a51f513e4e0698041058a3e4a7e4cf5f1f4d3eae0ad8db89f5303d473d4fa582b6) (q (ReplayFast.packedGroup 6 0xb5c7b9834d047201dc02e803b1fea1b747bd87790d923e1c23a83d9083a178482e8ece88573f3c6a94003855a01bc001842b19b9126623d865b1c2d10ae16b8239085602cc07280e9197a338c0d181cf0932332c68c81510ac633041b680f51fa912660e782e105ae08e407b8fd506da126239cc2e10933126468c442b85ae08e4215871599963464388c1510ac633041b682af0e723dfc37a815519c510ae68c82d7085632f43678ce303463aa41458cec8d9f0f340ad874688570f1c07b81d705c20b5c11c80770856338c3888fd506da0c3c1dc81f51a5e1b3c23d865b1a551c461e3842b19c6067c0d08ec7198110ae0eb82e103ce0f340cf842b03ce01ec17084750196005404b46e98b6e175a2b1c1f105c212661e383b888570b5c11c807700ba1bf47f38fde879b079c1e582e105ae08e40eb80f701f738dc7ea4003855a0b5c11c807700ba01bc07d80e501d203b466e8d2119c632f42158d2b06de068c3888fd5055e3ecc10380031f3a1ba47f18499011d03ee66e82ad05ae08e403b805d079a158c21587151a42338c1b78e7b0e220abc07d82070e723e747bf8fe3200e05fa38ac1a319c5158e11c85631a423f4c7f48dd28ac7020c16b82391a421d1c1b782af0e6e3e3413d814f19950f3615682d7047201dc02e806f0e2a0f342158d21197a338c1b78fe900f61c441578ccb040e1ce47ce80611efe3f8c0bf84750ac634bc0f982e3019538062be857a9ba7332c0a78cc08e2b0ab416b82390e2a0f361e682ad05ae08e403b805d1a4232f41b781d900f60abc39b8f9d1f1a3f8c13d8475199636de03090408e5b07640eb8dea8e2b3484671836f03420abc66087371f1a09ec66581511a3110ae0ec81cf1c610f36171806e855b01bc7008e5719f210ac6bb8037019e0ab417083cd0e5a388c0e78db70e2a39c40768e75204a3d0436e86e30532413c390817b02fe081c07d8dd29ce3073c0678037204a1b7436f86e3209e1bac390808d040e0a64187817b02fe196c07d8e751ba7160c2994db7878e3992396c06f1c02395c67c842b1aee0f3406780370e5a1c5405390250dba1b7c82786eb011a0a640bd80f7029e374a38ac06f1cae10ac38a8d768e5b380467c83cd019e00dc6db80f50e2a029c39690248e2b380438a8cf89c7b169c2e9472d8dba1b7c82786eb02f60a640464715879a033c7548e3d051639921e6c1a3034a388c7d28db6855b33e42158d77019e395c7008e711f92380472b8cf9085635dc067803700de0ab481243a98a5a0602156c1a31c4603a40d28db7033e39c40ec836f05b2033c02c80750dba1b9c7da87450ef21dbc156808b05c60ea4187864b079a196c73a44a98b2e08ba1e6c47b095239e42be81e9045d0ea61dd83cd0752053c6f0442b80de039403d8cf91c02395c3968e2301ae3eac7e48e7105c210ac01d8fff1c7910ae06b81cf00ce40941dd86dd0dc6413c39082070856374c07b817b02fa15841b68e7903ea0ee2215c06103e202b421587151ce93f4602c90070ef13f267d986dd204a000c0028e7a9f670dbc16c904f1f6a3a9c00782ae9f5703940cf81a11b6e3b1e02580968e5b1cb47324e7781ca3ffa396ce7719f201bc39681b91b6e00e47638f158dba01b2763ce0101ea0f3472b904f1d4e39c417081e702aa374c1dc81d720d53a9e1b781d902f539de0cf8e650e5b01bc7008e570e5a39c40aa81611ba639dc27f86c51cf11cb667c8fcf1c7a00ec07282d906de1cb4751c7371f5a01b2714c2e103ea40ca704c1f50855371e2de86208dc318bc065406f8dc201bc74d4dbb81fa0532056c1f100c202b26cbc2d71f0e3da404b86e5006a01b2037c6e100de3a1a6cac0370346019a387c49120b910ae1778f1482e316dc310406f8dc23834215823905a601bc16086e102e2068c6e38d1880df1b8470686e11b1205c421586e100de1c3c68c4d138b0a1dfe7fb8faf040d1c3e38780e71d821dfc763470f8e4a1c3c6de46e18dc2365472e8e091d02360403a8ea71c52073c0688d13006e365c6dd81511d46376a76dd04f02f93b5606886e30e420efc1024ea985864012753ce811c1236046898d9702b636ea6e3c037019e3f426cbc1a501ea00dc067823905ae409436e86df1f6a3dac15582af0586403a6cac6e100de10ac1698dc701ba36547018d5d04720b047534d959daa36546bd80370346073c06e839b00ce409436e86df209e3dac6cb8db902a2375c07b87851dca05ea6cbc0f51db5365616982391b2a00dc7544d958e1e351c0a8815f1b2a0b4c06e8d530f0a0d2c1a990771b2d393e11c805d204a1b747bd87790d923e1c23a83d90846393a76aced51a113e8e235808e9dab3e8c76a8cbd199600fc0a88cc09f4708e4169805d01ee01d406e8cbd0582068c7d182aa9dab08e41698cbd1d5303740d182c11fa1371e21582d30dc2371c7018d5d04720b040698ea785561cdc7d68cdd1d1f00dc8124dc788561b8403781711af6389c68480d305a6371c0aa8dd69b8f00dc81286df1ed61b7403a805d03ae03dc7f7877906963b547498e8f04663eac0d2832f024110ae700842b1cad1b8603786e11cba38247408d131d5238a46e38ea701ae073c16b823907363ecc81286dd1ef63ed47998f87055e0c6c34a835700ea3a8e07b8ea29f67039c01a80989d470b5c11c805d204a) (ReplayFast.packedGroup 6 0xb647bb409f872e0cf2037c07705b20dbc7db400380de0ab400180cd0146027c68480d701b6033c7138e931af63e1470181c31c820a2c74341c39b7200e403d823303860b840f387871d223a641b8c5e500da0cb67b7903a838708cc746827b0386375a13dc34d04f61c2c13a409f8006028405180cd055a01bc1b880d7019e027c6fa8d5d065a3e146d1432d80720e9c17083cb03ce0cb21d3ce15037e372c0aa8e0c837f0d340798f330e16052204fc00306e2033c06b80a3055a01bc04f8d6920ea351c0df8d9103ce0f2c1708039065b403478a41bf84720dbc15787371f1a09ec20e8155083d027e00180cd0e4a027a07dcde11d5d027e0018371055a01bc0df80d7013e028405180cd01f636b4716803901ea0b8411c83c7065a067c7ea836d0772031c78a823900ba3dec3648f8707b21084839432d85c20f1c11c805d00da365c36e85e10d9240341ec80c70842417471940fb81460cb46de82e103ce028c1e580f5047202841d3819f01f50e9e066809a865b0f2c17081e7201a1b74145832d007201b2196cdb3007601b20dfc00306e2035c1568239014606fc7188dad06de00e41e641bf80060dc405182ad037e36f401c84991d5d06fe0aa80a301b60e9c19680f50072126411c809f014601740df801d009e3b3403686dd1ef61b247c383db0bc2416476741bf819a02620dec1bf037a1af224cc23906de0f3675182ae865b37041968d9c874f08e4769836f055e1cdc7c6827b1bda0554760437199ba000c156806f06e20e9c1e68cbd01a2338c68c81510d9e332a1e6c3a71a32012c0a88ccb02b6338c06f8d2b01ee0b841e382390142028c0668ff31faa0db437b43a78472028c1d38747197a034467183cd0e290e9e04f80a10146330424c83a71a32028c050809f0932338c06f8d2b01ea08e47ea836d05c20f1c3888ccb0def0ee40fa8d2f09fe142469684311a4d158e32d830e8933346473b8ced008a079c07a8155199608e402e90490e720d4c1a5836d055e1bdc39b8fb10da23e1c2d684c50cd50dc61b882ad0006028c68c815109310dc6156823906e234847d48cc0893308e46908ccb06de09ec7e682ae86e334641b883a799820684671437182aa3484665832d869a4122001c2ad00de000c1b883a7065a3a1a215c4bf0a650cb61e382e10736380c178832d1b7205446eb81d701ee10ac6bd8037204a1b74827849902f60db476a83b903ce389a24cc1a302b6389a215cdb902a2375c07b81d7078e0b84072828b009639047fa86dd0dc6413c3908ff302f605f41b683b903ea079c74b8e2707cf1584103432d9c0600e481286dd209e0cb46bd81a50932375c7f7834b08550cb601c90250dbe3dac36e904f1c0603d41458e4107ce0484196842b1bae12660aa85631c4e0db437a442b8072409436e904f01ea0e6c0eb837302f50f9e072807b078e0b840cf84990342375c71381e7045e058474a84ff0a063a5c748857300ca032a1d3c0031d0e000c156837100de380c74683a71af600dc81286df1ed61bac0ec805d00ea0b6c36e87791ef640546eb828b1c8208cc81d83e708550e9e74683a71c0512660aa8e27034210ae0a88db8874f039403d82db03b240546eb806100ea01741458e4100763fd436e877908ea0b8c06581e503e6389c74b847b1d26196c18783bb00ce402c0cf8f5d1b710dc66848003855a01bc0018371074e385c1d38e0d01ca0b8416b83c7051637f47fa842b0dba0734806442b85c20b5c03b805d1fea1b741878779201a12640fa8e1a874f10ac0ed81cf20d20e9c396842b039a0b8416b83cb1aa50e9e396842b074e073c0e682e105ae3fd436e900d079638b2396c42b039a0b8416b83c720f110ae3968dc50855365623d8778885710ac1cd82f11b1238b41df8d949b8b1cb421582e105ae0f2c0f38d53a01a1b74837442b84720b5c83882af06da0b841e385631b8a0a2c11c82d720e20aac6a9807700ba38dc36e86e30ef2403439081f51c3e10ac7268e529aa70b5c03b803b0586354c07b8e4e9c6f3fd481280371ae137161e382e103ce0ee2396ce371b8a38b471c872d1b7938e607287249c4701840f880ca9b8b3fdc36e82d704723ed4157836d00ba01dc3bc904f01ca01ec17083c7061e0ee405f81f50e4a371471180f502fa1cb42b58e389c9b159c1034dc58cb6371271bc2e105ae0f2c0f39078874f39dc724437180060dc403782ad074e385e6ae82d7047241c415582c31bfa0a2c70643a79c2a385c0e98df5074e1b747fa90251bfa00e47e781b91b450e9e16b82391ef63ed479983a7055d385e70a8e171bea383416b82391c6e393436e86e31ef63ed43908f3320020aba726cff5051637f271bc0e51c47067c04d4e179c1a385416b901502aa372a6f5c03708d6374e8128dcf9fba023a215cd710346387a20fc42b1b1110766a98fd31b390f9e82783e686e301bc1568003083a107c757841f028a374c16b82391fea1b747bd8fb51e663e1c157869506e20d5a396c2d7047201dc02e80f50072068481286dd0dc6413c364872102fa081c2628fd0883f0b5c11c836f20e20aba1f3c0f5034a1b240be808f024616b420f84c507fa0f9a215cfd31b79107616b8239083a37ac1b78fc9055e067c39b8fad1fea40946e780370855107616b872d1ee60d3475780f7083a374e1458e4c883b)))) (q (q (ReplayFast.packedGroup 6 0x15f403d807d0f2e0e54870909b104e08740e381c10aaa044485b50e1872a01ec03e90df8ab608740e350dda1a6435c41390af1052436e0ba8fd8a1b316a43085051a0a2022c17882c8a1af1a447a950d58116356a869c5191c59246e316863b123543462a88da89c1f020403d807d1ab6383423384b11c1d433e3dc8365212a1a4435385110a2e1f54115816aa19b147427650cb8d221a92864c313066142ee1ca807b00fa42ea863c1110391431612d8fb8a187110c2228f74a13b20e485586910aa6154484e86a6a1830b0c15f8d7ea17f1e740ba888ea17b16a42e84da9810201f42b7854a9b3f01fc6cf90bd034606946d450bd9b3e01ec03f8d3b0342358a855d0ab0f5542ee2ac8225038d42e628c88d2a12320043fc90910ff942de26f84bf105142be040807d0aa642ba85ac111066142ce2d482a12163112430a50af89921532856c55f0a69382e0ba8e0a9be30a841bc4d9f80f601fc03e8d571be2069c6cf4ccb88fa332a853c31b214d42ae0ba88d6a1531a441ab4da180f601f46f98d5b034e3682853c17506e9429601b90251fba1e02851c51909bd428644885191119427e4528519119d427645f851911e5426e4138519105d426603d807d0ab2087c0e35097873a0f0284ac02701720532849c5191ddd357e0d381a11abd424628c908f897e137a6b6c1a51ad938462d2866a9b7f36fc70881a51b1942367e28f710291422e0278098a1130a841b9424f849a093c34050878d02093c1c4508581da12e2841c05d04661b22840c07908fe1de283fc2db03c21be283ec137068941ee074907983ce032a83bc0e920eb07a4065507384820ad2838c1e705c20f2c1dc506f897e14d2836c5a90ba541a680680cb00fa0e22832c2f9077d418607580e31a91417e15f82a8a09300dc233808ea08317dc14150379efe1bbc047503183ae03dc0bd50278da6129280fc4bf1dfd403e7ee808c9b9b011c6e6500d80fe0b9c065500b8aaa0722381c4db0e064092803c0f301ee34ca381c7030245401636686dea0030b4411a82bf05553ffe0f5810502993fce0f6837f05ce0ee27f5c37f1ded3fa604584729fbf039404c4fd58a4e16727e6cfcd07ad3f4e23285869fa314a47864fcd9c52168a7e4c4bd0a26137a7dbc5a70cd53ece2d385d09f570d9c7864fa982660cfa7d2c13b06ba0cfa7c2c5570d793dde2ab84ec9ee703fc0cb4f5d87f6137278ac4c909d93b5631186bc9da7039c25c4ecf80e601dc766c25b05953b1633385d29d87189c32e4ea98aa613242774ea3863e0e2274cc4c909e53a5e039807710b13a5613483409d2714643534e9184d20a52746c41309e939ee074859b03d23c5a73cc4b10b4539d630186a49ce3145426f4e57844a0f42729c5551c6d393e1fd84ec9c6f06342a44dcb88263cba6dec311066123ae18483d691a7137c33086a6917316ec2dc80328f4f13242a3478b8cee151a2a2c36507a914ee28a8eee86ef01d403c87a709760ddc29c88d286ef0ddc6de88eb0a761e9c31686371b961e2c038807900e601dc267854508ba152a44ac1e70452032a2a2c4d10cee18dc31c86c70a8a07b472780cb032e12dc1bf859f19c635ea3d3c3771b7a23ac29d8dcb0f1601c403a8079112a22e471b87a71a5a234c2a481871c9f18e431b80cb044612dc2cf4e3786ee36f447584b11c6d393631c80ca9c6f36f44758dcb0a7601d40398e369c5b1a3c35342238446084c06548959b7a23ac29d8dcb112a37b628f859a92431444353489580f201cc24b846f112924660a08342922b1444480c13509dd216617c82c88a7701d403c855f0ade234c260853a86ef36f44758dcb00f201dc70a88d30ade22541bb854b0a8e19c433b86c7122a07b41778dbd11d61e2c038807900e601dc32080cb10b218646bd80e719c6167a42cc39b1b7a21644754377923222541bb88b91b7a23ac2b78ded1c5a1b1c1cd861b0c2e2404490868310b3216435e4e39823a06b242cc07500f201cc2378859092e1e9c71bc59f03f206aa480c9010c9e125c2cd85111c671a3c351490180f201cc30189010bae38c61fd84709c370e4c70d4e2d8d161a644908e1f8a2a1a9a70dc26906792456309891486ef36f4475891909920ddc345869912421a9430189010a3a385e20984ec86ef36f4475856f099215242a3868700ea01dc363839b05de123c324861b0d020df41bb4e1580ea01e4701c4c10a71372e03a80790aa2155c6e54dfd87360f026decdbd1bdb24546f0c07900ee184a6ebc15f0389216603a807707220dde1bb88589b9722e469688d29b7b18b46de89189b8b0c541bc4dc184820ada6dec8951b7301e40398d969b6701e403b8d2e9b5b0d6c1a24d9d8d161a9a6cbc49f08dd364636183849ad301d40398d53840206aa697c5a90c2934b625f853899db01743af8f9b1ed21be4005903a99c701ec07180ca99bb013c04b43ad86de0eb2254c0eb0951332e1f08710998307a40759030997b00f43a3c0d920491ce6069846900860242396c55903951c5601e8711884a409c812470b9d8613fc76246f785c6196c24486488d9f149c2d045f382160c7c0cb45ed877a074c033449983ba0d340a4441f81aa010c235809082e318940b8441d8dba40921fac02f0202040c1f9d05d079b17b42f98680874f156c35e42ad87ea0fcc34041c380ee) (ReplayFast.packedGroup 6 0x1cac81d423d847a19aa898c543033144be06080b106ca0c3a6b0c1a703423582896c2f9078944ae14585d8a25307747ca5125834e4492893c07704721b32892c0d1011d448e3828712a2431a748744785869a1e1288fc2c5012144761508ee4a23708042c6511984723d9288bc25b06693e1e16b8f86a22b018c147511380c643e2888c6630661443e2da85d8a21b1ec410088868ebb01d43ae50e584664392884c0c3004a4422885c3e1089d333625f84dc995b442c65681a51999442e0d381a119554426311845ca20f4014812471180220014388510586261e5a881c6270bad440601e902521ff102487ec7230dbd1c561ed8714a1f7196c14950f985e20a3a87bc313097a404287ac3af071a0f4a879c44908dd43c62aa86bca1df1a64876c36b1e9d43a6032806321cf16d42fd50e585a63d92365c6cb2075094633d867f04a1438628b8976a1bf128c86acfdb0ed91d563aa8764a19f0fac22d50bf81ea06940be50ab8a823d6a84ec52f0301426e1fc8680a123150c78244e980a61064274843ca0b304240a65051891e186c1fc845ca08f088c70d502182ea14d2755c08b035d3a7634c86aa9d130e3435e4e7d8876416421f4e498cce0cca71fc5a90b9d386e2ac859e9c1f180c702c5d10cbe1a926fdc1e72019372633284d90ba51c9635c86b7038e1c940e24dc78b6a175a6d4c5a70b9d36862d5860e9af3103c20b80329adf0d7c0b4491b8032411a417c51f1d511e66027809c8e17020403f8dc689f301ec03e821d0381021604286ad10ce20bc42f836510321a443dd909512361a94353860310ae1c2c040807f02e221741cd869100f635bc42a90bb0f320d5c1aa84f91af2022c425470b86220c4c70d87ec89f31444040834b0d8a13e4810870a923702143568867105e217c40c86911236216c30086a49adf144428c884f02d2044409d90c90fd9246e348869d0d8e18ec42e891b1ea621526a8c4130875246e2af856f10a6130477f884a865b0cb4812482f805202ec4178633050520be184811b86ca0a4a044ce8b1b1e0b0474e408586ca02147e88088822b0d947e84089810a42ec08a83650fce1ed403d807d1146022c868882f11bd021608a8365010201fc35687e7023642bc46f88a3010a439c4974085822a1ab41b2811b114642bc46f87e70f1a020403d8071002e01fc014807d02e2244c48d87b5072a156c0e48141102e09b412d8dfb1ade392471f817702f202240428299053a430a48dc8a300f601f4045882f82ea356a3f5c25b058d1e5e34a85ab0cd51e2640b811d0f69046e08a86ad0fce046c3c480bd015e12e4316892f11460c6c3cb82a106ca196c165808b0f6a0e541e7839b06e51e5e08a87970c5a24ba3cbc1150fce0d94150807b00fe196c3cb82c51af11e5e03f8e7c8f130d9408a811b0d5a1f9c47f831b0f2e24d418483650cba1ae431183cf0f1224ba3cbc8a311960204015801700fe127c3cb892f02e2244c20c84011d6d1e5e1508e888f130e6c84446af810201f42aa854a86f31a647a74375893e161a08dc11506ca020403e8847023620bc1ba8829215e209c1bc8fc90abe04442a5854f0d76155433f8797067e04743f5437980f601f428984bd0b1207e426f811103821e5c0d08da086eb01ec03e83750f2e0e5486f83750f2e0e54417807b00fa209c1bc81c90a6304447e44379905e158441384bf0d6e207c7a7808100fe19d43108eff10710dd60ba8fd9105d046e08a884706ca046c85d879702ea0de43dc411b86ca020403e88290aa2153433b85290d5d04561b29095219e426c84883750f2e20bc298811521a220a208ac8270f1201ec038807f00fa05d4696881f011611146ab8d51035a06ac14e811b022a3aac79b4531a15e20a40ba837980f601f46ad808b103d0dd6867909b212a0d94848853112360c6c03d807d1b5205d41bc8d5b1b920b0416183751c0a37ec1a682851bfd36a684d8531215e233c1158365212a147c0b5491ba15e1e843488365010201fc3ce86a512361e940b890e70f55246e30190b30bfe246c3d54531a19e426c84885311c1e414429d88ad05420c6c6d48378a0a3433c84d83652122383c8288891115a020403f88f302e2239c03d802b002e022c8705051a19e426c1b290910a62383c03d807d0a7622340458d5b1b5305d46d488a49c2308ac1e84e0f8a761e7a298c365219e426c848808100fe42742a885310542383c3d090e50f39383e18d82a121120de41cd9051217d14c6867909b06ca424484e85510d6e0c6c3488e110a6218b444d90ab1c1d3846040807f0f3e1e843d584bf1c2114c618d807b00fa14c444d90ab21a914c634880bb010201ec03f802900fa05c431085a50b7a0a0c00190e9011619ac6ad8531114a2364468860321d710042e750e9911a19ac25f888e9c2338443104df1863637c284ec3650f46224404588ad010201ec015801700fe01f46bc8d5b054242740b888e721c310642008d86a12342ec41790e12121439e15090e588923a1a86ec40109b942de31386bca13701ec03e90dd216e426c1ca90dea137433c86e909506ca426c85b90e50f4a43143c9813b1dde14440b450e5a15e1e84040807f02e21eac3ce90e388923b8285bd09b216e15f484850b7a136424c3cf5091863601ec03e8395043a071c0e08555022204cc1989090a137)) (q (ReplayFast.packedGroup 6 0xcd2911c5171661488610083c4a43f0b8c32e521da2563d3a90dc2530bb1486655491fd13d1485e18580caa42b3bbc4a0516984b645ea331c335066219a433184e10b9a1a92816c1f90789280e7778a0295070e6c1c149d3861640b229ed2030a7a2a0c8b489d3152247f459e516988823d9c8b451ff84b60cba8b4c6330882368459d4e3d8c663d9c58489cf16762a34045869523fd2a0e901853d088228cc7b38a2e92cf1a547e1453d950618cc29e9169242a259c49d89871302100412d8e3ca42b110454186331ece36844bf521192fe255c2d58695062644dc353920b89ae0cc28b4ca830882252c7b389469507155448286371c6d14f6905853d023a11048b48a83219247bc4d8453da41614f4220918d1ece4842909d0c9150d484608e920d241e022c0d79211219229ca908c20121922ac455086990a4b1494355520fa19226b2906d0c914fd482e220920b23e114f61c6853ca417110431992099ece368452752079446458c51052059332458c4cd5203a34e3782900c04d013947fe238846f092e0fec3538511086947f612d8feca3f7100469784710586453a482c555072224128fcc16f011638e284dc3f7213547de129910ea3eb05bc6a951f381160b2a8f8c99d14a228948f7c40123db022c23851eb933a289404581aaa3d3013404b51e78626475a8f2c68d0d4d478e8648aa8a3c3007404b51df8802477608e916ca3b7424c50251d987360efa8ebc253065d475626881950a912a0e8648a82a2d34324556453d875e45a4363853d23a719e478d51d1890611728e7c4970cb947365a59163168547268e48d2f2397458c52b51c994a21f0c527516da2da13828e3c40109c547162898b68a387047446951c1897a43728dfc3f109161172449c8930d8d46f618984c10cd5411604084ed09de0fac8224b6ba2c62daa8ddc51f0b3946e60888fcaa36f00b47ad51b586260cca8d9c1f9078146c610780caa35f04747e54db39b6618528d3c3f9234d46b61fd85d6a3573bbc4ae51a98ac216228d3c3eb0bad469630186a8a347169c89b51a1823a467e10081aea33b169c2fe85cea337169c384c3130e1146661bd86c6a32f04740d7518d897a46328cac4bd1ce1455e8ab816a9ea71a3c7a951938a2613728c8c11d1f9142e608e90b8a31f1454716518d823a39c28c5ceef12ad462608e90c8a30f047426f5185931e04745a651838a52166a8c0c1e3019545fe1298334a2fb0474198517b823a0cd28bcc51102cd45de10081a8a2eb1a64363517384022c128b8cc25194e160c650516f972a0d345c64c21984215fc2c28c22a2db19a41984c219842160c65151698d7a459633686c6a1bf036c86f41c383b2070a689c0db1a2501be0ec806e8e6b036c39a51638bfe44e283fc05d20fd451606b8206875b0b641d641bf83ba06fa13dc2db04f50fd624983f4a23f19f48b14d6d8d1e35b2020c041223d449e02e9126a13b076c84e4fa381aa3e8a83dc2e120f537ae06a8dea9ec7037c7b14f4b81ba3d2a866c55721991fde2a987f6a24b11dc8a250ab83de44c27d4c3971f51410601f91249f4b0e4c7d24fb38bfa3eca79bc2ed208112a60f484a89e4b016c79b4781819e1e0278dc38d1e493b3e18f91648fe307bc85547e18c3a3c6a39fc2e50e7d1f4e767807300ee0b2c3e944618c461f743f080b701360264492801d08c11f8631187dd08be1174492801d01391f764058e97013114de3ee86230a6e189448487f10fc2096c8b4516b809a09b28b4c07300ee0b2c3f04f7788be117426483eb09e53b3e3e9825b11c938de22f845d00620fdc71b82ba9d2f006c00e82b7019211726f0c48f08b936e615b8241051d36ce3328538924b1ae435b8905831a23c62a4867f0711226603a80771b8921f635b8dec901702d405b82b7006211723eec5370fe201cc03b8de1124a1f743138ecd12091f5e12087bc8f9b12543e4c2e901951f0e2d586148f7b0ba415b45378d6e1fc43e1887d0a6e01cc03c8de11b72202c2378497045640e229bc7bd1bc2157c3e1807500f201cc74b87d71b7211c429b880b07f610043e68f770f911ef66f087bc90fb22643f847bd90fa18943de48999bc21f0c35b807900e636e4237880b092e21d6293859a8f7b01cc03b87bd1d9a21d2449c6790705203e115859c8faf1f5c31287dc901701cc03b88f10c4a1f4c76688e49007044419a47ff844a386a3fbc18d228d1f0e03c80770f86189430988988f87224c76787c28fe31fc403c807308de202c40191691b66203c03c80730fe2127c3ff847107f610047bb87f6901718946f0880aa2d338543fd4f778a3a3dda6d9c6230c4e202c6d98802a2cf1a6c8764f7789923dda8b2c38f0705458e78d838aa2c319f42fd515f8b6e18942ec515d81b21b2a8adcf712049456618f838f0709455e6dd816ca2ab039c04d4f13857e3c4a365c7110d95454e028814295ab180c3008ad4a2a3180c3008b76a29f10048364df988023fa26b6c515097a143a6b0cd611ada37e28a6c55709dd452e5a3840116453d0601b8f40a1570434855514984660b6c13a5147899215222e0c5c1006545161ee8465089d3bf61238efca28701242e68408a2830d8c7a7513f847e0a0a89ec21d072a0f4289dc07501ee075c7ba51398d1a1a92454c5150a2e22a289bc3130cd544d625d84dca267) (q (ReplayFast.packedGroup 6 0x90491c5289a4962ca486b8a889653492c8c78b28898b463c2625273872249ca942c55f0d8d131e313910e898b492c26284c721c64a12943cfed008a0c4c89b85b325054a1686b8a908ea30d940b644c7898a492c86b8a7a898b492c0cf85c706da22ac45389cd166a2c1c2248a8b06261a44198832f04b209549418665098a131c30a86c905861d442058470a5073bfc3358ef903b616c493ac0f524e94a0677789f8a4a314cc9288538a4ff0d9489e527d8abe14ca93dc6d104aa3fb293cc5b51c1d49de12a86d0a4eb05ec7bf86d4a4e7499479491ef0bba006c35b904aa4c72c649318b531df22dca825c1c520960722938c4bf1df136ce2248db2a4df1a9c33084dca4db1124236526b84d6177a934c6910d1a2a3a933c3130d220d52932c67d0b7647ba931cb53097e2ce2916c02d09a648b2930d2490705497e04184729e4f156c09a8f27211607224feca0521c627f2928c16f24a149768718a28a4b716ac308525987a20a2c1e952579472287c77c8a48a4ab079c0e25253870a0e1c03f9248a4a3157c921524f80fa01fc1c3524d8cd20c4c91e524b88264882924c325064e00ca72ec07d00f607226edcddb069a3972923c21b02c949163338610a46f0e1c03f9236a487474c9185241875e0f4291fc1350ab60e440e491ef1e4e006c04c523d953e2a1c55d923b8ac23bfa91cc2dd056d48de1d792359e760ba41c35233892a15ea7b6c1231eda081a918c3af0d8d42de34290b6a45f0fac22e522d8d0a0c942dd8680a44b0a1c7a752218ab604d429084f4a42308841e94987826a261a907c16f1df148368eb85daa413475c2ee51f185f248928f5c313218f0ccc1658083218d44e6189904586620f140888fab83f20712727c2f92441383e7f68b6b84a6176a58ac60122712be624f8ae5811611ba552c2f90ca526f63468691156526ee12989a38b6a176a4c0c2c5066925ee1328eec9277096c70749058d1e1a92405c1b1033106be4f28b65035347f45524193927206a42a98193099241142a441938352064c0d785231f5506be0d48553032613242a4816f0fee06bc22089bb101628644a58a49040247aa405c553099215240b7897b1016260449d825b1fda256a405c9050aa6132457c880b137a096c19986670ba6148c7274905a2ee202e08885231d51064e0d489050aa613242a48193101524160d487f7035e26ec2a984c90a9205bc4828b25131a2c0c58a8b72920b18cc4d18ae5120a2602572c553099215240b78ae5022218dc7bb4b1592ce27ca572d177035a2b9404589bc92f72c544bd91f113c9268e5b58b648db327cc8fe8aba86070c0c14641af93461b640d486870aa606ba903c25b20d948168fe8a9ea39b096c8e65203953e47f44ef51ef87120e1417382b68db31b6449c51cd866647bc2e946d9835213242a9854903261b64405c68710163a22888c111219121f6258887c90170ebc40546d993761b62571c5bb04ca1762509d1110d4d26ee31392028db31b642208f6693270fec29084ec8db306a43fb84c90aa6152436c89ed15fa26140b79045163e2da44b3c08b1aa51b660d487f712ce13242a98549208a264c4dd86d90a22284a36cd1630db23baa4ddd0e10d4e3bac34686d98c661b624c9c441035213242a9854902de41144c98f6715c647c44dd4993835211047b38992942746fc2a984c909da0fac22e84830879264e26485530a9205bc2208993162647c44f049938992154c2a4816f22ee04442478f7692cf06a43fb8993128e259c319894892cf259c4a04993835213242a9854902de110482292051326354c7b391cc9327284c8f88992a08b481c22e8031004a007428f9044a40f120c6f65205932e287c8f8c08b08e206b48f7c3fb022213ca8e6ca21011626628e5c52109dd47268648eef0222469e28884eea213015402884f29d8b189c8d34e3d8cf217ea71bc517166534be8e58a5e934718dc22f41a9835224e24c3c21d03952596762832e92a3120c22f4939891e117a492c25b1dd51f0e0d284708a7b146455041a9888214f435886b70c4e46fc0d48633035e249449c87c312da25bc4a9896712e524e68e68b3c8f8738f47b38b4088c314246a641a98a7a189c35b86b1088218cc0d78925035211843e18981131a24168b189868f8746345928b7d23de27ca230d1f1129506a629e89250d6e1ac40d781a913461f0c313844108c226148fd896888c318cc2308441120a47ec49c49258d6e24942478e36927325944b38950920b18cc31386b90d6e442490847c38c661104482893f13e2249414b87c2920b11848e48633088234bc8b18297120a24e28e4c6270d721adc49b9109831a0724872c1112329268e35b86b1035e18cc31384411346439451491fb14a9439687291fb240d43964a38925052e47224d1d2051341202e88486b90102224c24786391016032a0d7c69922ea18dc22e905107ee15241be86808353067c29e862708c214dc35c86b70882439408e81a9035e445c90641a9823a483c697829711e2224c0b783af0352268c0fc9177219226ac25886cea1cb18cc3139208835f022c08e91d5088238e40b7846f035e152447881cf01be0fdc14b8efd1d2e11743e182c90596050c23a90e51a7148ae0c983b70a9219dc36349a3823a43244d1522983f237f2913c519148d48961e282cd034e) (ReplayFast.packedGroup 6 0xd0c2ad81af0cfe431a874c7f7035e0c7c87790e914bd1fde7a987f6a39b144477749e7835e0d0c33f818d1ca615dc2aa854d026a279a8dec5a923993dde2248f6693b3156c8e647f7a1de27642d481af1eee26d434b87f7237a277a3fbc3430ab60c4433f87f7031a1534843c577216a279a7bbc9d90686156c2d481af062219fc8e649e78ab63dda4ecc3430ab606bc18f867f21de497452187f7031a15342bb81351eed06be91f908713b213140d749d9a47e421c26287d306864aa41b689e70fa327644d587d1033e4a1c4e149e7a47e486419590870d1e1a948fe85ff0c062a8c31989e68b8316fc2e05219a1de421c90c923ea52f096c2e85257831a0e1291fd087068648dc9548a39098248fc0b79256a3d70e448f5524d87220d0c8f5c14106be0cfa4d8ceef136143de9498fd8a10f3d4c84350c784b60cd419781110cce4a242795087a10e43bc91b925d21ee05bc86350f78a5a47ac26090f6a3d7199494b50c7a1de48dc843925d0686156c1c88389052e47ac2d490c704b649cc4da51eb93e647ac55d50c7a4ba14b41a1855b21de431c7f689b4a18f0e4492690c6a4bb43bc92e8a5ea10f43bc91b92ab210e063494c5087868643bc8439202a5570d0c8778a4325530634843c391070a1a1c26487f70d86421a4fdc26304ce00ca298c36511d50d0e4fd84c50a620d0c8c78b308a630d0c26289fb21a614c287cc355077e09bc87c4531a1ae2a321a1c9fb21de13141c88b6916820d0c226cb3702de06347ec8b5886871314877834314aa2da44f68b7d0a622d6425f92a715fa2444486891315620c4c7f687970662096412a8b79022e18cc5bf82f920ca0f141d083a3040648d40b7844d1a5948d61c89234a54f2bf41cd8ab120ca0c4c5bf87970c662de2298cafd122224341c8818d0aaa2ac428984bd1f924044088811f022e16c42d981c50da207e41e08589078a0e841d1856705ee1be21a1c4c521de2da41c8853116b20c7c7e48fd9022205bc79483428a630c7c1c8818d1e5214c41a146f38de6128a952c5191dd633342e686a8a533480c52150bd8cbe1742328d0bd0ca20afc86c5297a1ee16a47ec8b5ea1ef404494c49fba47627ec94b918f21ed4a8e77789fea1ef43bc5b98a4d155212f42d4901093f727ec86989fb247643bc95086d921de48ec4fd92a10b524a8c12d90f713694a8e87789fb229e3fb454352a18a2612f426e929d880228a24fdd23b21de4a744fd929f04b6435c4d3529f8a2e3baa94ec9d7146e096c7f68a94a537470458852999fb22a7a4f3d29913cd4a1e189833109821a5c9435299954e47f45255297945a27348fe8a8aa3d7096c8f550118626404294ac25b1f654a4e0b781c4a5230c9c8f7528f8a2647028fdc44923f54a3624f858ca5170e6c832528987f6174a863c25b218d421e84391ee889b112c2268f74a50312548ba527b82a205540e25279891a15ea93bc5131e59414e0329052a4e70c4c2609010a4cb0d841bc5263855a4172262c4c524770c7c91bc35f1f5148b6246845ea43f09a42ed51ada35a333290bc16f20dd48361cd9174a417412c8edc04f0391476632e921f0c6e485a89cc49f0ca5411614385fa9d2f11246d04e0f85f219426ebc4170bb5131687784c493fb05846eb48f1806248b23eec2f705e61bea27ed21b1db9131692584c51d2e27f427e8a29146e29344788a6089fb492c2628e9713fa13f44fd8519247a1f7494049fba1ae27ea27ed24b09fa27f6262818d07222cdc4fe47dd893e1f7259bc3af246d27f692584c51d2e0e440c692650aaa27f482291391c1e2cdc4788ae6966f0e44262818d24ca492c74b89fd208a155489c8e0f166e23c624f85130fbb06342aa83910b1a161c0fc855f038e23c43ee854a966f272c59b8a869c1f2af428984bd09ba0fec707513993ae2bc45a68b37152941164fe84c51d2e06342aa839113d22bd45ba82f922722aa274bc555072242da594c48d08b927f6262924b1652434c28b89fc96531a3c70f8b28966f0c4c17c904496530e44262818d0aaa492c85b88ad139a2ba459b82f923b248d24fec9fd1dde29ba4fec18d0aaa0e4450981112096071400d81f923de0f0433f839b0a9a3a5c1c344c5898a27f4521924b231e28aa4fed24b098a27f451b8a29149a12fc91d8a5e93fb1314594924b23b6482c90685191dde27f291eceef140d483e1fd8ccca41b1464940520ba1c628728edd24b23b628ca874ceef14093eae0b78faa9653492c27ed18f1459131692584c509fa2cbc5a9851316512dae90587969653492c27e8b5f165e2a7c25e831309ba1e5c1fd927916b913f65948b6b0a262ca45b590e9097e067c1b68b1911fa23e44f48eff15523fb4189825904aa0cc427e9282a1d3144c5b94b6b965212fc66684df0222045c08f8b6b24c643a487189caa1d312fc1fd920f0722067c1b6923d0f2e483477c83fd1dfe05bc03a855f0aca49cc0bd86790e2649dc8748dc70d6e1b1c0e281c90c8a191c1db8ce2a4ef247493d520da41a2c8a91ec4bf2479483e188831324e6483c543526387f612fc925819f06da2c6447e88f913d2498c1fe8eff02de076c939817b06220cbc93b871296d72ca425f8ccd07f62aec1898fed16d616942da866b0d2a2e0a594d24b16722d2c8718b0e898b131459490d3251148362da920ca473))))) (q (q (q (ReplayFast.packedGroup 6 0x44343d8811d1b55179e421882b0ac2236c2af80c1017e019403180611d76148446385e71bbe398c1a68ddd0772394c8868f0f1c55179e25e831300c6018428485e71ba13aee03280611d7614246f24eb1a1de221a756c253051d377603280611bba14247564e3f831a37be1c883849203156c4804de38c3e1172061c0c31b3a145c4154dd58ab604d48e548fb8a423aa247ac4bd0a1523be7d7902491d3247c03180611baa17946f740c3a1de0d944748843126220ac06180b100c6018445084b9093e399c6f1834d0d823ac2474c06306120a4a471c413220522a61b2816a905720ac45488e921de23ec89088e30c6618ec47a88ef0c0638fc77751219152448447448a9a1de23ec34786a521de23ec2ff88e30bc222a471650838a4246f2454c0250a2222a42098e7c883b00ec841841ca50f0c6c1ce83549c7f030c05880650a2212e471f83fb086d46f62098d84a307104c6e350c39152231c28988fa875b07641d64fd1872e4aa2475c39311d53e262aa91bc8083034c0204f158aaa4a1a70bc38f259d36162a98f14953701e486149bd80b63e224c0d2db035120de4c083c48b230efc1608d848a53154498043638a5226f41b1859109622ae42ba868f107220dc77a86a50c02191c55945918d1e149c2c8859d0aae4bfc35349bd86d62aea294c36309623f4455d85270b2220e441b8ab90a52180c3008aad156616d40b5816d01fa225435b89bd0b3922562eb8ae31af114a67e8890515750d8e2c8889506c6168c2948e2d15750d8e1b185910d9e149c4dec57522ad256e0a68323067d0d8e2ab8a9112b628141b1918f1575256e2ac895b0aa22a6c26085571522461c44ac5910a22168c2ab92ff1d3a2aea2c8c839106e164470b88950d8e079c17789bd1576460c983c0eb1f7926f670b88950d8e079c1778591107220dc11480cb091219142cd85111379225644a8ab9260e2aec34785950b2e1a9c35292ff0c062ab4985c413087d4c261c3810b03314c1e2ca8e170d5526f64de86a6912b385c41c8837260e1b1c31b82ef11294c1e2ba8839106e4c1a70bc6991576385c8c78a90a60f08a453a4e178d322aec2c886770d161a7455986a722c6144470b8aac9c9b147c8a64dfd85f20f0a53ac6371c99164611581f914ea37f42c8855715224c2441c88370d8e45d4345869d1576145455982170452032c31b9306a6130bbc36391750d161a7431c8abb0a2a2acc983cab90c021a8a982c3cf26070b8c83b43b187660ec4065480f8a3e203a980c56f0b3d49061c69240a5ff145454852fd80fa02042a64ec99d92142475d52fb873a0efa97cc33525ef138c3fc52f58b7210442eb52f39ef21b7a978c1c11ffe058a977c5f50d014bb61ca82250e594bae0af8292821f492408752e9899213347ad52e78ab604d472e410f8ab63bb40878032a5cb078c7ad52e383ce0702970c5bb25a94b7e019818924a54b7609a821f0a3e16740e087f109dd363e7258d8f05863a2a96dc39125554b660f781c0a5af0afc1df4e4580fa01fc1c44e419ae239141608e40a5ab189c2ec51b7a36e0ad2963c081258d4b4e0fa8384a50f062c9434fa380863e8a968c24105754b3e18f833ea59b0a8416352cb83da3d6a964c2a11b894b1e1f58032a58b4aec4d043f787ee116a961c1f120b14ab67dc8aca9d4f06cc0db816c8e9b03d4753874d07590b2e15082ca830f130425e8b2e825f061c2a4410fa55a04bc1c88189021e055c0e252c18072409295cc62725720aea95fc31521114af60848680a57728441508a5ea573188431882b4825b04b401952b786420c8c01952b5809e404a959c1f302d54ac60a08344a55f060c093820f03814ab62ad8eed006604bc27752ab8ab21af20e4c1cb0392083c7ad52a982660d12953c21f0b4146c608081030d01086e10d91b0a54715542a35299862a0c4c533406f847201ba943c4d10a914a0e3628386a4bb133c22e524d802a00940328419087548fe248843ca46b3ffc0b252199ffe07128f5c5ff0c0629628dec18d0a9944464f8825b14b543a610f85a2a1af166c2d18573044512be25784b720d142f6258843c91d70d6c47549b18cfe26c2843d0bd0d45279e4fd833c93cb035c81249d98a4e39e24d8c56f1ca524564fa825b14c123968e08b248fef149c21f45258d361492328c391076e06141c244c58b5244da1a1c29721b106be2fe865083531fdc28881a9098a06bc8778b69068619fc188831f148a0cc40888515166223862ad84ee868706a40d784c506864aa45a78b6513c243bc5b4836d23d62914550855b11ca23840cf869106264724198832f0976095412c928316251fde0d484c5035e43bc5b48eef154106be0d490ef098a06bc5be8517098a43bc0d481af1c5a2df23e8c3fb087506be7a981ae889b435c50041af898a06a48778391089a13140d490ef13da06bc52a87d116b2244c2608fd9254e05bc91a47d3a2222ac23e8c4c5035243bc52a83430ab613240c692a91ca615341889086835f0c7c92641a98fee06bc18f87d1149206a44f247d1835e19fc1a1855b122a26c44f383430b521fdc0d783110cfe13141b687d313b21f424d8c1af063e1fdc95190ef0fee06bc18f8a4d0cfe0d0c2ad89e9062246f23fbc1af0cfe0d0c2ad8915035e1fdc874921906220cbc12d89b0a43343a43fb90ef13e6) (ReplayFast.packedGroup 6 0x4de449786c51a52237c85793771195344603e8cdb00fe341c5d080bb015e4dd436286331a3e4de449a836f0d72219c744888b061e1f9c17c8d10a6ff0dbc68f537580fa336c0409374a6fb152c46f537980fa336c03f8d07003e00ac00b8d1f24a60dbc433537791464de49bb5373a1a2237c22488a29a474dcc877807b1976020469389130bfa24d4316892f26f2348c9bdc46911454de601580171146106422490af11bd4dde2008d22a6eb152c69488dea6e7248c1b58d16865300c40178328a6e301fc0408170a6df0c640898330a53b4a7451b536d8d6219729b5c48f0a8d4da68f58a4f0c02294a9b3c5431e214d9606d80d918c94d8e333832e841b40947d7820ca6c3038417d535f844a167264fc23318430b4c81d4c1f8a22308460f85810b0a327a99bc43b266e3372646c42d19194d7634286830d12295408e8984a6b70a0c146535981b63f129abc02b20b94d562cb843ca6a7119c86f535192fa047459c44b7896e4cc29a7c6850d061a1c9a6cb41169a4d2e2fe8b46a69308743a85347828a05a29a2c2531f714d0e30086031ec94cfe3428687267e4d06300860316754cfe3428687267b2cfc99dc5ff16891e2608886b30d6a1a0c34386891cba1e244654e7b8d661ac425890571cf639e299cc4b50cb940a635986b520514cde073843ca66b1acc999c4b3266308a42d1532f8d6619c405e932da5fa15ea982c50309fe324a921c1e903c6490a940c3af250245d41c6930524814cae1508edca6530ebc1e7532784b63812992c04b01394c0e24a9302a5a707bc96942098b060822991c05901b20b4437d4f93877a0b547c953218d6e1ae40e34ffb9ff63fd298fc60312fd4c6634385530d793db628f84f49be703cc0e88f6c8eab15442ac819888130f7422887550811356e98c8df31ab54c762ad84f2a63701fc1749306a633069c6ad531785b609e298ac61f056d43fe01e83dd08d243fc989c0cf204936c63248c01892a1b1a5d9c3b10d8d2ec65d98c01034e2ec25d9c1a503422eca6d3c84f023a1fb26b3cd4b1b4e068c6d84d5b9ace06846ad4df3834a37ca988c9130fce096c40b530f806e0232986c0f702f94c061ca81c6849f093c15a52ff891a150c8674d1d8a5e3472694cd290a5e349a979c1d100cd3fee7fd82faa59f179436552a985b61de290bc3e108fa1092906c483245d44ce0fc8557226546f63a18f4aa267147c2d146f19a8234c46998d390de234ea893c031005e0ca41f64ea581be3a927b2cb63167614645bc4ced89160fc482e49c999da109400680111ec90fe61fc854d0a92176c1f58b28938f016c02e8358938b449c89949c389861b424e0c5510ade15224bdc2ed227d18d687789cb0c6a38b23e2c055207e09b23e0c21d072a14c231ad0ef139614544e085171386155c28887c10f8a18d44e486030c0227144e385b508263a342ed8f2f027225ea31ac4b11cf240142cd843d042e08a424880cb0c6a1c5a8aec47709493c0e02a826c934b269493289ca934b26948ae89c70bfe18044e289c90c4e3c0c20991bc87df0d7c1f7515da2ba271430186331391472e95b803302520cfa7f1ceed1fc546f629d89c09bdb155c2588deca2bb1f043e282690b6a176c2ec86b9082e103c95b835f0679451e13485b5067a448635c85d8a10f180c843500589621fda7f1c13b0a4213c21f7c62704d22b8c78185d906820fbc029812900650fe633d85490a9a0fe45944fc7891a116a7c7c4590a8d3c9628a896a9e1f0e341c383d303c64c1a768c3091f8d3aee2fb843a9ce709647dc4e6f80aa4b1a729d20d0781390614b82c31c8138d62978dfe9c5f0b4c8ae4e2b856206a26eec1e300fa03ac7c7444f83c6065a049c3e108fa017c03c81d70dfe3f8c3b38f9d0dd6113c15481750125374e01c80f50342035c0be92f3204936ae07a81cf02f9366e2348dd29b2316040ea914499870414855470380721c0a474c0e70906025c00e845a91b7127c2c545e78aa6451a287d2850b1114361cf83be8843035c792803922b507f67a9882a81871a6441581fd0a2e204c06181fd0a2201842108f0f02ca0444211d0c9108510860fe86770a22240486141fd8186367428790ef1026179c87786770d1620ac758869d123e210c18988e9118e12f421084230f1e015c2c4910d03fa080c46d850d028e330a46dd0ef10861a2c33c928706aa218c1cd839111ea0e1490b88da998709cc1388f7509ba01247f648f58cf219dc0c68e5307223642474d0ef10561484480910d0b11179e6ce90ef018619dc7158d9d0a1e43bc34588f5118d143e34c8d9d1056204c0618eb10d3a247c2b088db0ace15a42af868b0cee179c2878509084223a44218313105614840b0815f118e0d64421878f00c2015c13882731b56330c6cd8117023e40140364dab90861e3c06080bf00c2015c88682031ca61de443183b90dba0e747fb8cc88a1f367440980c31d621a2c33b8e2b118e36ac25e8ddd0a1d36ae71588c7108620ac06080bf00ca018c739816102be36ac729886307720e747374ddd8cee030c6ce8e2b10860d341398ddc9c5720ac0328521120244347878e349bbb030c6ce88130cee20ac06080bf00ca008400a88c71bba3b441dc8e531e1e050c6d54ddd8f1e20ac06080bf00ca05840af8dab1ca6218c1dc8e2f1a3e3e0c7dc4dab80ca)) (q (ReplayFast.packedGroup 6 0x19ec3104cd9810e02f4015916720b91e363fc87f3238e2012292c087017a00ac3c6852520b91e3666c86330f19339608e8d4699b7157c77f478d99b218ec66c80870172009c497814d0f1a42ec3da90d111be336c1cd8cab26e6339266dd0bb0f6a211c66d83af214e219a672c08100fa219c1b281751c19336e03e8cab10ce0d94705478d925e222c4238697126a02ec057808121a2237c3c685f719b61f9c18782f926e6376a66dc935111602ec057808100fe01f43f3830f05f2376473f8e071d42396c1a5860d20791e363c6888a99b3021c05e9356995f020403f807d1c4e0dbc6fa429980f601fc03e8d5506de358a043ccaf01f6021c932888a81f71d7c0424087995e0a64932835f108e02ec05c8caf0ebe0eec1dc808700520a0c84a808105220a4c07d825304d20bc448987e70b4e0b349bd85d2853332bc04392651245021e6579265010e32bc3af9095108e219c02c80bb015e020403d807f00fa02143f38cd311160e743198935061e0be47038e7f1d3e35fc7508dd9053a0a6423e83e1019e00dc89d4cd78b5633261508610995f43bc03f807d0126222c65789351992335c3da8391070e1e361cd878c99af33248778093111632bc49a88470f1a205c18980bb003e0204015801700fe01f41cd925307161ae433c867d0c4236c4198811d1fda232c8c1931099ab02ec057830e999343bc049888b195e24d442380bb0172219c1dc839d19aa3d541ce807d19b233247034cd5810e43bc049888b108e219c1ce80bb01720ee46578935102e335466b8cd985f21f9a66bc07b00fe39fc7f68d7f21823d0266ac88b073a3d52657d0ef102e024c4458caf10ce211c3f38ee5054224bc9b891fd1225332640b817511be42bc8c488ca995f021c8778caf0fce024c445808100f601fc66a86bb07221ed466b862d125e332486888a311be022c2248d891af6364c144828b05360a7c6bb8d7100760dc266bc7e70176020403d807f005201f41cd838b0cfe18cc31692fd12460a0c49788df1146022c2248d930bca35da657d0ef102e211c05d80290c660a0c6574cd5a1de01fc049807d070e18b41cd888b199212c4293843c999323fc0d48f450f693316290843c99770e340424cb990a60a8446b41c3a17a08ba043c1c3010e32e465d8cc5017602bc18784c7050a33ba662c3af195532ee04280bb015e18cc1874cb9810e070c9b880bb00f601fc0148283012633146698cbb0516332465c8cd519ae0b0c3dc87bb19ee1efa66bcceb0bca339266acd070bca33c2664ccd300fe216c41a887b122e1f6c150839d1a0933160e180af0176021c049830f0c4e01fc03e8cc519f60e2c33c867d24393316877808701261d7c65d828b0736211c491881711161a5418990f8997702ec014828306f2248c67a85e51a2d024e66a8cbe810f021c0498cd30ebe02ec0148283051e094c8778cd7108d32e665d85e5196132be18982a7a3ae0a3a049c0870386024c6778cd3075e222c3df8379050e0a9a3c6d0650fcd024e0e18087017602e41dd85b50d3a18cc2fd83b90ebe0e6c03f807d01260de467982870d720e2418882a70f721a5c87c42a780f601fc67382a5854a32bc15f8cb4854b0b041618ce8812701ec03f8847102e24d43f382f91a0232d41618fec810f070c9b8808100f601c403f807d197e43bc3c68847125e222c67d8cc5212a219c66d839d19b2341465c8d211a1e332415282a1054e034c23e83e103ae03dc04986fb1eea11247bf808702f933169b8807b00fe01f41c38cc50d721f9c88782871a0632dc1608d0c99f7070c4458847017601fc014807d12460a0c67b88670ebe0e2c1c388170cfa1ae48f385d899ef336c1ce85e519ed33e603f807d10aa1d7c1c58dbd1001336e03f807d1a0e4dfc66d4cf38b6a1a6c2fd9225221d33be2da869d0bf5337e33e912099af3fb440b4cd5875e0212669c0bb017202141dc4cd18cf24582662c07f00fa0e2c88f8e3c8e1734dc2e68d4283871c2c68881c30bca43bc49141c3804e02e405d80290506070c0a68cc4838702ec0148283010233e41f0847d00f632c403e8cd100fe33c402f80bd017201c407b81d70a1233fc3628cf705b20dbc2818cfd038615ec29681810e323dfc3b386fb08a6034c06a860b19e61bdc67d41c38b26165467d8cdf01aa068c0e14ccf8346081a65fc085195701fc03e8cbe8e1701fc03e863b0e1618cc65590ef199e32fc0424ccf8656222c49a80bb015e005c014830f0fce09b498882f919d132fe1c68386995743bc03e892f102e4564042888b00fa4564433807f108e0e7468282a10fcd1c2e38580811a3201f466b83790d8a18cc6698d1d11bd1d7e03f807d071e3a8a385c36b0e151d6e3f189270542217a385c63b1a22244c49785a90c1e18ec49786c50c66334c46f85e100f611f41f084250eb61d7c3758f690e163e1c2248cab0a5e32fc67f8287051233bc0208d14995701ec03e8cd119560a1c1448ccf00823352669c08100fa347c2a5470b810201fc03e8cd31a161c2c297937c99cf32cc67382c51a011c2e3198935017a02bc04086b70e1624bc68f88df1a46155c47f84b91146127c2248d2a9a47232c48980810056005c4518419080211246924d1f817a02bc01580170aa242bc25c841908713446040807d1a4e336c69190ef1226344435b86bb0e16) (q (ReplayFast.packedGroup 6 0x212c44d87cf9dca207a3d0c62d06be4344164875f017202bc11780bb017201ec03e83b90f420efc1e28d5b073a080467c47a190720a8440c4669810e01a43af81bb0b1a0b2c178888f0f42022c3168cb9059116361cb8133213219a4414909f1ddd0b2e26382cb0f4616343d2d0d10f9d1e8e868886e8b1b0b2c86880690ebe214c0dd862d19723b9441442cb80d20b2c129835f05290b2e03481bb098e18b404382cb0fbe1f2c4d287bf0f221f5428c914f040216343ec84971d850b2e03481bb098e02e4057822f0c5a1d7c04382cb0f461ff443684971d86197435b87a5010201f42a5855f0a621622436c5310b191e8e47587a08597224468088550f46022c16547fd840221a442491f28f4b336446841bb80d202ec05781bb0f3a33ca0ddc0bb015e06ec3cec0fb061e0d7c748478d9106217c41f8927223a1f8a0ddcd05010e434486981ba898f03ec03441bb898e021a034c08100f6009c00b807d00d204440dd87a502864c843ce8555038e15341c8867b0f1a021c3fe886d1f961454427486d8a2a1fe23fec0871426204497b860307f6175c402478d80fa020400b8027028615542a6867b00f6071c1c893210222021c3fe878c904f342404347fd802e009c0a1807b00fa1554040854d0cf64c84088802b07f610642ec825325f2144473c85308f1b021c2eb90050a621e347e58f5310a91e763fe806902220cd43d287fd00fa06ec03d8017004e01a40a1932102221f3c12d88d10d0a4dc44c0879c8f4b01a408887a4837701a40888027002e06ec0a187a5a15e1e943fe41bb80d20444043808100fa087c0dd8135104e153425d80871ea639c44564827a13e234c452479d9f96214a034c79d00d11fb67a988f68f3b021c85790d10a6238b2334c07b00fa402a298c5150a2e22b2263c8f70c06239a034c4c700d21ff429880870d1e1a9c3ce8668898f1ff445284c70f4204743d2d0c91051131e03487fd0a62087c263479f84a63baa263c087213e1f3c4928eeb11a2094c26391e511a914c60fc8087017a02bc67988d9111e1f3c29888a50f3e1e8410f88cf213e4a323cfc08b232d14c6290841319e212e421f4069810e01ec03e81c100d21ff43d08d9f19fa14c467988d926e2180446b88d50c1a16d4414869121920c4c777811d0cd6144445284bb1b9514c603480870a6219a646885ff0c662352298c0690ffa021c29886690f3b145c67888ce8cd301ec03e81c10f42340c28f8f53119d14c603d807d03821e8433488a480d301ec03e81c1010e42bc034853126e21e743c987f9101a367c67e8515215e1fe48688801097a1e7c3f7911b09ba11943f9479f8f6e0a8465a87ec8f3b01ec03e81c1010e1e743d287a923ca42bc28a879e8f4b021c85780b9004e1e9445d91e50a221eae0a681648f4b42bc334c11d0cd11e7604384c704a601ec03e81c1215e32cc334811d1fda209a298c07b00fa070485780870f5601ec03e90af00d2021c6cf879d0f4a047408c88b50bfe14c4656886d00da1b747da8f7b1f0e209c3488fed23fa499c1d0928704ae0aa23d2ccef010d14c665d85308f3b021c3ce90af232a1fe23ced0af010e4654864882680d342bc03d807d0382021c0348d050f3a180c40287a5023a43447e488e68f3b01ec03e81c110221e743d64069a15e01ec03e81c100d220443d688c50f3b04748688fc911ed01a6857808700f601f40e0879d196601a467b8d0f10da0474864881c9a1f0d9405c80271a1b05340b14cf78fda1fbc65ac3af19c101a6043807b00fa07043ce8cb3017602bc1dd830f19ee1edc3f982f90116359465a8d5900d234f267bc087215e33dc684d18f0f9533de0438601215e2a948969065092e08041cd8ce11b4e33dc42a86b720713386040807f00fa0e1c1c586bb0cfe1532659d0af0f57463c3cf479da6e242bc03d807d0382020403f8d0d0f561e4c3cf83150f221e7415090891b8a0764198811f022e05f4389904f1f5a1c6c0368ce11a1232cc0688467154a0812686cd9f1a1a0c546cf9371215e343c150917d117d343e857917d0f9534369b8880d05421eda685c413134521763f1875b10ba2272682c087118a180c45a4807810e4dc431588050bfe201a475d0af0f3e463c04348498ebe2124475937110fe0a843df48eb8ebe212468288eb0c560a8443f48eb91d61efa683c2a110b9341604388770bfe21ea44dc84b0542226a42ec08100f601fc03e808b1af6355c224817510b9340e6b08d669a03021c47993710c56239c2ff88ec99fb020403d807d1f3233f46fa81a71ab933fe28e8e788cd3189c198866906260cd412985df07f613844134cfd810201ec03e8f991b4533ee35b8413017a02bc01584b91b8e417421a4cf786620c5419a885b23ee33a2509ca13010d33ce04388d90c062342678c5570a3a3a32677c8050bfe18cc4034ceb810e21dc301888299d3021c42b860310bd336645288d7229e223a292c0870fc6180c3ec40878a4a336447f8087215e237c4518ce921c624ba043ccd90a4a021c4658ce919d624bc05e802b20ba228c47f80bd015e020403e8633126a12e424f8cef11be153c2a584bb0d6e144c26e83fb0802371c4894cef810211242b08ed699d7021c05e802b20ba157c66c88cb0a4a23fc31989351146144c1ba4ce999b24dc43168913126a17f431d892299cf) (ReplayFast.packedGroup 6 0x1942fb8d391a9e0b4c00f86471982352465487f30de2351a3f9c07908ee01aa378cca90bee34e42f081e9175a1b146a087f31a621bc41a68d43262e3dbc65e47fd9ef6408a3fccff719511bc61f485f716524244305861f0d8a1bc23f9c14d20b2041c1e647efa02a34c23efc7df1a7d1fb68128ca88fc70a1c69f47df8fb6055469a47db839e3ffc69947d989de24047b947d5a27e0a523e7c0d704091f2e5cc83bd17391efe5788963023a286a097c555025d1eee2fb82ed0926417401882828f731ee46e184691a911ee623584651a8d1ede06d90d50f191eb6018824b25aa10623d4cc3917d2140c61947a5a2962de23cec1b90f391e8e02a84188f43033c852479d8096050a3cdc04f0f231a1434387908f27014c0a1479187d610623c6c46522b9198e3428687003640fa1f3c1d71efe1c841f3817c8c6b08cc13d459181b6435425344c797ee4c1464842a7842e168205ec2170b39021e085819680d327ec1a0401f854e007c2588633017a00ac293905d0879007e153801f00d24dc43198087122e23b48718896810f021c00f806926e2131c2c888f31d2e22422c8d1e526e2428428c8e97117d131e153801f0c6600ac20985211cf90f0e8168164803f0a9c00b80290786007c3df836506120a5407d826c803f131c00f825b078616447f6881c8b23005c01484c7065609b427c82a6898f0f0c15380170052131c13687ef09f30d941848294898f0f0c1538087003e17fc07d863310f50f0e04382a7003e01a41e184c709f21f2c3db8663254a1e443ea85258ab2087c4ec44f9898e0f0c0438069054e007c27c8807101a1fe48fd87f289f3249412d832f0cce174c1fd90050a61131e0438069054e007c2ff84c70fb618d43158f770fbd131e03482a7003e0f0c27c8081002e00a413680b9015e01ec01384c7100e1fcc40687930116112423885cd1ae1131e29083bb04b60cbc19a86670222174c1fd9005098d13e6043801f00f6005c03e855b026a412c0e08391043e3d4c40087d5218a21521e1c75f010e0a9c00f85ff078618cc42d43c386be1d7c04383bb003e0a9c03480bb0172020431683b9078616a427c87b90d220c6c1ce9055207a3aba27cd0b305421f3a1e1c07b0fbe20e41ce85911dc906ee0a081ba803f0a9c316801700520f0c136880509f221dc04382a700d2007c015807f00fa241c4198691062643e41cd839d0c66215c481925307161e5c35d867f097e472445a44f987860a9c00b802906ca0c241368294878703ec3af88570fb20d7c05d80b900f601fc43b883307720e742c88e84854f021c15383c30c0613e43af835f19d21494675878d04de20cc34892868f1b02ec057875b861e0a4a292c0fb09f30a9c04383c30c06201427c8ceb06ca14941378833197e0e6c9334525802e00a416544f9854e021c1e18603100a02ec057801700520eec292826d061e0be4147826f10660c4c3488eef078a0cc428881f902223d1c1ac43c387862044043918f1c5a23142889095027635ba1e1c2a712160f0c3d68663118a13e408890c9107d198e043811d0cc513e6153852107861eb4043807b00fa13e467583651b7e05b4115851711ed13e615385210786021c48580b9004e01fc03e84f9229a12ec33f868f0f5607e41e0839b0716217c18a8fb90b1b172c33544f9877602e40578027098f08bc3d543c3854e242c043807b00fa0f0c0e0821f0fd90f0e1538087022204d43318d04859709b414842a780d2021c05d80af010201ec03f93710596163415388c5124e1f8c25f8449078621743ad87ad1af61e3440884c7058a3a0418784f92176044485188f68f1b04cc27c878c898f0a9c9b882cb0b1a01a4493844907863ee442f43c38fc62314040807b004e005c3af879d1022050c3d6808b19c90a9e2c69371059602ec05783c30f421e6c187806926e21d7c3ce84c7010e1e8c22486010f5216d43d282a68f5322ec41a91890f510a9e224860f0cce0a9a263c7b70fde0be4263479d87221e723d2c75f010201ec3d287b70fde0be46c08e9b050e39023d2c26f010e007c015801700fa1e9435c92530736499c40e90650f711e96040910f0bae0a1c1fd8e9b0c9a11b23d0c087059616341e187a10f460a8441347a39df601a23d0d18f109d1e7684c81a887874dc41e18069059622fc043879d07f61454666479da6e216d490f89a3101a094c7f688388f3701f4334c38d166d163604382cb231e22321e1c087124e180448b42cb85964dc403483c310d21efc43f84490a42104c910843f0f36125c57243c3817a02e40578521082610fc25c822b219a416445442cb878604d408883bb05964dc403480bb015e020403d807f061e1634408889d124e1f8c3d68449011636046bd82bf0669163604380690c0216343db87db066a104c4dd458da6e20be4263807f00fa0cc419a8fcb20ca0c44129839b0716342c42d44c7810201ec40687f30f2611240458d80878714846788cfb1d190b2e05d80af0f3906ee1cb855b1cb901a603481bb0276148484a8d6e853304cc72e41bb80d21d7c04380b9015e131c2c682cb05e206ec3e589a50f7e1eec3c887a5045e1f5428c820122360f0c14c8467195d06ee05784c7010e01a40dd858d05960bc405c86690f4221a43cd87a3011608bc42482c88f43021c31687fd1966022c3d047fd8ebe)))) (q (q (ReplayFast.packedGroup 6 0x235a473cd3308ba236602e860b0c3e01be0378d3a919f233c6a6848111af217c6a248cf975a217c6a288cf08fa351a467c8cf0c5a2ca2469c6e3020a34cc0ec8075000e17d469c805d10ee1bec0138021001211d442b80ca919f192445fc61b112f1afc34048778042009c00480cd0752032c2448d488bf3182c15b8d3a8be317c42fc86808beb2eb40848107005a17ba003c2cf0bea00b4003863b05051c6601788968beb001c167802d0506191400382cf0042009c016800901961c6415e8d3b05a234f443b85f510a921de18586488e33009c1678021000e00bc00c802d175a492438c85ef850617bc9774719805e009c01080192492001c167802d0212043469882830bee351443b837f9dfa0e2a003c2cf005a34e416b8d3b056e34e416d8d4110ba34e416b8d3b0c3e351c30582db1a82233c1bf8d3306da0b4c69e8027117e32a4010907b1a6a02ac078852f213a1c4c38c8fad0ece114c00389e4919f34e416d8d4105ae34ec0168ef6917f34e416b8d3b059e00b432082b690930024244884890b71b0430e86809053075442d47718bc217dc3c18d4484f30b8c7de427380ee0afc7b0400984f235241d4800908f6353446b8ca8801332a413c8d49075220a469c827300ea00040048d3303d607b46988d4122b61262139c7711a6a09e46a483a904e620a469c81cd11ae01ac6a682db05a6160c7fb86e30e420efc105477184f235241d48273105234e40e681e303ce32a46998d4100ea0b6c03543a981b632a2139cca9075220a469c82db04e6350447688d2875317843b88d4b11d600041d447718ee235140e6842f1a8600f47f88079119d1dc613c8d49117e34c40f28d3501be11e40f58d3300ea07344148d3900ba07c46a082db03e635342c18ca90df61dc4063856d0a5a14bc6a38ff1219e00f46a148bf84f2352423c88291a72073445f8d3501be14246a681f503de3504699900705b60d3403a89bc917f07a4230427984f232a213dc34d229109e66a788291a7209e406b8d3503ca078c0f38d311a6635041a688bf04f63c7400286e300d909e613c88291a7207344738d450bca272416d88d91a8123b67b88ff691d720a469c88d711d63532473c8e71a8e01e44148d3911ae353413c84311a9623ae7fb8fad20fe35040f884ff1a61239e4148d3904f210b46a1803d07520b5c69d861f237d0ea64148d3900ba07347c080751a6607ac0f683a884f3029446b8d4d0902351413c902291af20a469c81cd03e607d469888d59f2a35021d4c7ef1a8109e67bd904f015620a469c88d50bc23e1c81d82791a7608c400783a91a620d346a081f51a9a13fc2188d4a8753073406380c503d607cc6998d4d08fe351c1f8861f057a118c1b683a891ab02944148d39039a235c6a088d51a9a07cc7ca8d3091af07d46a688d588fe233e6768d469053231441488bb81b232a2414c8d7039a031469f8287195234dc02c88d5119e1b946a687431052350416a90811a8e22ec69881e51a6a3c4c69d8247262922ee69f88291a820b5465488d50dca1d0c4678d4d1f5a01641438d3711ae413c38388bb1a6a239c17d8509057e35147718d3a905307c446c8d311a8a20a479b48e7839a07940f181e7117e34c469990071a820e841ce8075030215ac37c48d983e207d42308d3091af1b7465488d59ca2231245fc1e503c622fa469c1f103da22fe45f8d3091a3036c23d8ff0919f07d40f488bb1a6923164528d3c9177229445d48bf9e6234ca45dc0c5116b34f4456cca91a820ef416a80d70fc634dc01d8ffb057e34ec1238ee30e520adc6a285e10c3e332c6a348a5851234fa44ec0db1fe120a61238d3b047e34dc0148023113a17dc2fa88291a892276018885f113721dc6a248978bee217e249905c81470b3c031801f014617843948283227e34ec0168d3705a234f44478d310a12217c448ce091a99223e0f8814c8147028c665803b10a9223624f820b11070e841df487f81d236da434c47707ba114240fc2ed092619223c6c64d0f191c2e1b781808beb32a411a82530bee35146a785e1019a02dc01d902519961b7436f8d471f6a17d436d8d3d057e4004130860b245e1c2a2fac0ed1a9217d423c87db8bee35122fac0e91a6a03340598077175a207c6a287db05b235042f785f510d221ee69888778a122172434c14d020e4af23edc0591f061de43ed8d30903f03b46a4803b103e178436e8f7b10d221b62fb8d3890d308d416b903a90bf03b46a48869019a32a40768d4901d234d442f8d39016a21dc6a2886d050521de0748d351952074402c80cd0a123fd46a68fad109e21be3628d4090db00c405b905c90d311dc23c8d4719da351242fc07703a20b5c7c18f9508f6350442ec6c51a990aa616882bf1ff63e7c154483583aa20d469a485b88f63c1a42bc0cd0ff1215669f82871a6d214e0e982d50ef1213e03b82d90df11bc605280a908f211dc23d8d451a8e35340408ced26061bc469e484b9ede09e2424c2d305ae34f480e8d3a907f0294054906101d211e423b847b1a7a35146a38d4d0de233b241cc5e51a9d20d624a8d4d0a1213ec69881571a9520ce01d881e905338242304827801e09d240fc0db20492076070864d094d0bf615f82fc903301dc88c48119a763fcc6994807a41a350a402ce090fe7007c6a7432d8002002c19646f18bc2) (q (ReplayFast.packedGroup 6 0x352406583a90926123c6a283ad9a8e40243b086e70ff109ce2478d47092a35341f0807900be0ea423a826f047e091c69b8d3b05a220d413986fd0df219347f38f9b2002109430685070bd10d1e45284911a7a41741f48d43007a0fc46a387b70c9a353a196c8bb202d0af669881dd0fdd09e62db85dc80df007c45d8d3d07523524004806f0f0e351406b8d351a62140c6a581611a7d04366a7801f085a350c654805900ca002469c8849021a351c0528d3d052632f436e8f7b04f2350415e8d35263634ec799834d02aa34c215ec8bb000a00240e9814d0fdd09e60048d4f003e01940528d3d11760bbc9838d3510ba08e60ea9080821b34e41f880651a9e007c2168d43195200240528d3d197a1b747bd91bf0c3e34ec7c385e110bd02960768278800f32a4003886f014a02a4031806b9f2a34e2003c7f30012001c1719032800f34d46548d3d00d634e43628ca9000e22b2035c78510dd001e17682ef1a721e146a04005975a00bc0028d4500d634cc085810d000e11d4240847d1a9a351c2a188bf08c501be45d806e800f0cb46a6800711760af4037c2e31a79001e0378d31065a353400381dd10dd001e0038d4105de08e41d683471a71001e0028d4500de34c41d68d39069a0fcc11c8839000e0eb47c58d3887e70fcc03b82e91a750fce1d68d3900de34c402d80070df23ec41748f331a750eb6176806b1a660434085802d175a17ba1a8c48d26cd0d3e246854308b50af60108027001203341d480cb090e352213ac5e1050508e60358d33005e00b403b80791a76351c247861f057a0654231406b847201ac69c806f1a62075c03a80051a8a001c0788021004e0024171887704ea032c0768d4908f214244de834f1a9909d60378d31000a351424a8460847301bc698806b1a7208e41a68274865b00146a2806f0a1234c211ccd3d047209d66a0806f1a62001444d4239847222ec0358d3904ea00146a2806f1a620084013800908ea11e4065906119521e1469a4239917601ac69c806f1a62075c0028d45000e03c401780c905de0ba46a08d3b069a0dbc11c8275030211f42968d470c86118a182c2df050501ae035802d05cf0bb4141406b80d60bac43b806f1a62075c03a80051a8a016c00387f90dba1de4240885c84eb01bc698807503ae03c400389bc80d700146a28021004e0024176806b08ea11e40658d4920c203b445a8d3480d70bb443b85e100de34c40eb8075000a351400383511951001613a886d195209d42f0800500de34c41a6806b1a8234fc05081d103ae34d469983c91fe60b8669d87fd1f0d01ae013806f1a6200141a68d41000e09d42f0830519520b840048d3f05ce34f41e387871a920ea440c8d3b1fe634cc03a806a85cf32a418282750bc2001c45d832d00d50b8617082e71a7a34ec45d8818860b32a418280a51fed0c16002806f1a620c146a4847b1a9a1c6469c834f869a21ba182c06f08620c1441f8164860b1b747bd847504ea21b413a85e1000a01bc698802100120d347c38d41201a34ea13ac02f20ba12146a483a900de34c402d8475092235340ef80070916351c03c87790dba13fc6a5842f1a863f146544005800a12446a6806f1a6211d40ef84851a920ea407880070916351c03c89bc800b001438c8d38800b32a41a78f1d0dc61c347b4800704ea001469e80a5060900160038005204909d63a38005800a09d21a7c06f1a6200bc5d6834f03ae34cc085810d07e50d3e0378d3101e20522182c2e300de34c400380f10042009c00480cb019a03a46548d3503a205244de8f1d00021b8c81242ff914a34e211cc7131f6208e4157c34d04e901be017834f11ae01bc1768d3905d234ec11c8007055e20e481d42af80de0bb469c805d020a34cc1778d4105d234ec1b7823905c634f445d82ff019201d400380f1005e1cac7d88f9d1ef21be4157818108fa182c182434f80de0bb469c82e91a7608e41718d3d11760bbc6a080c9020a34cc0848107000e2eb42f083cd1a8a0d3c398903a860b14b42318d4685ff01bc05a81051a66008401381db03b235347048d4080df009c0108009075a032c066806f1a8217d469c805d020a34cc03a8109020e001c078802f005a2eb436086c50d0235340ed84531a8e11fc840852f0df61bfc39e8f7f0ece42741b685bd057a34ec40c85e10c920ee432583bb060a0bfc69e45bd8c1616f447544538c3611721d6c8770fbe041469985f51a7211d403a8347800e017437c8fad0ff101be2fa8d3900ba04146998075000e03c401681d910ee234c7bf806f08ea124c24a848f0dfe35146a68d470ece14bc84e83e106de17e4229406f91a63dfc43b81051a6617d469c8109020e00b45d6806f0bc20f346a2834f068e34ea1a7c1d9000e03c4017823906de20647c3818108fa1cac2968d471f3a118c30582ae868f18ec15b406f91a63dfc43b81051a6607642fa8d390212041c078802f005a233c473806f1a8e236415b8f191a7614b4385406f805e239c43b81051a6607642fa8d39020e042446788d30e963dfc078802d175a01bc15b8d3b0d7e0dbc1d6868103020d3c1a385a5207901be02e8bad0c161afc340861d00dd239e43b81051a6601d400381d90bea34e402e802f020e042446786ff0ece234c7bf80f1005a35344738d470a5e42741b78d3b056e182c475c45307c2) (ReplayFast.packedGroup 6 0x3f341fc4809881a13b23f9c51f12011bde1da8386878f1bdc3f9868f078e1a9237bc68f0fe6297432386a50c06294437b8575101220343478ef51c3e1a9c5198511261520662ac8f3c902312fc847853502224a4a407c55926bd201e6c2920d0f4d1bde29386f6900b03647c046f78dee1674402822b1431201637b859b092e1fcc40388049017122408648078dee48a42ce480594ba45d4398880b14bd1bde3f98a5d0d7615642a88a3f100a168424b8e9d14be1bdc50c88070e62202e1e3864e900f1fcc1cd8a5d20ca267237bc94b140a1bdc1cd83af214e283a37bc7310dee0f4a402c1f9045628644028e5314bd20162ab918f14651fce3f984b1100a1adc313887d0b3629445128a330a224702402c52709621fcc404880d0b42415c074821714e91ff62ab880e8ff31a1c7c247f389621fcc404880d0aea47623f9c7f30d6e27623f9c5950c4e29443198e9d1a5d1fbe3e7872907051fb632080ca8fc7022c16647dfa60619723edc31506651f3e17582828f6f169c87547458e8a1b1a3c2c3af0e8a48c232ac49f0ca91d86113876084f3189413c4771871a4ca23b3d3630ba11d8618383d68e970744103474587a24c0c1e7419b832e066c0f785468e631a74363472ba0b61b1a21bcf050e2a10da38cc5cd00da43f420547158906116a386cd911f5e2792381c0f50e05012e0e3804b03891c2e02c82d31f011bfe05780b9045d01a61af8557027613bc33f84cb099a01a237ec0ff03311bc607f81e303311b8624790ce8d97010c06881a3206e05f230dc35f1fa117e624f864e8beb1d5435e45ef912a2b8c45c8d7924d517a631886e08b7b0e4c6d645638b6a375a283c0e505250dbe7598e8b06de384a25bc9f513d2127c4e544618102123483a406b80d6360c6b982bf1af9114e35d83d0884b07bc93c43f9872a395a1f9c5fd0c9d0f2631b84b701950f1e52b860114b90eb618a825b25920a8476681a506650eae20984f10cf6440a1d3c39712310d468af83f8868f13fc1ab432d8626475c8af42e1a432058a16bc0e7012d0af60f191b71c2e03fc40542a987221a1c1d3427388f607843bc410d85de41e2054c1a71f25028e1ca83d280d701ac74182c31c8d01ae16282c11c8500960f692e2801b0b8c2b1400ba02600748e8400981be3652003c04f258d0016002800b1a72001c6a082d51189001e0058d39114a002c69c8ca9001200140558025019a34f407782d1000e34ec6a28d4f0e52028c2f08d470e2a187c403400b9a7e001416b8d3b05b6350401280b1109235241698d3d05c234c465480091a6a02ac05380cd078e002c69b803b1fea1b8c37387210ede1b147f98d4d1a66160c7b18fef111a437a005c00505a60a2c69e4009800a00940748d3d05aa35041708d311136001e00282d11a760b4c7718d38800b00940588005000e1bc48304007800a003401280ef1a6a001c6a2810d10aa32a40068d3d004a033405a80091fea1b743728fb50e8601ac69d8f1300163502035c005000e3b8c6a2400d800a02a41708d31004a033465480ed1a9211ec0068d4d1a721b1446a400d800e3514654847b1a9a17dc1a3400785c234c401284790902352483080071a99002e11a82a8800b00141708d31004a0334654805900160eec03586dd0dc600343908d3503a21f3c3bc8075035900361e48d3e801700141708d31001a002c0ef885c80d7215c012400b80160092006c07700ea2042005c0cd195201647d3400585c234c401280cd195235040ee806b118a00940668ca905c234c46a081dd00d60b846988d4103ba32a402c8025019a002c3bc86dd001a350c1398035007634dc11f8025016a02c40578ca9000a0a0c2f08033258e0fa46a38fa11a8909ce1708d311a8207746548059004a03340058f80801b32a401e8272801735041708d310002002c0068d3704e61b747bd82af0fc634e2139c025019a1fb2006c2f104a60a3c0128d4104e634d483080771a761ca4654800d004a03347fa86dd0eb21dc2139cca900ea34cc00082e11a62077401280cd000a00241de85ed1fea067c36e81970e8a0db41d5406f8b2a0d42012c0251a8a01bc1708d3103ba35040eb8d3300fa01940ef889080df0eb469d807f057a00946a2806500de09cc69c82d3195222ec02c8009065a1be403c8d4709161f221d6c2bd00de09cc69c82d3195222ec02c80770df20cb6654832d00dd0af61d68d4d00de09cc69c82d3117632a417082bd1a8200946a2806510090eb603782731a720b4c45d8ca905c20af46a080251a8a0194004847b08fe35246a382ef1f210b86002800902990096002800905c202a40a6802485c332a403788bb04e634e416983ac804b0fcc6a4806f04e634e41698ca9117634c469f80250bc21b2c2408d4d000e140c0b08d4a804b34c41f98d4900de09cc69c82d3195222ec0048d4f0bca0ddc7178fa11f2e351c6a6800705c24c6c30f802516510fce03782731a720b4c65488bb08f20eb641c86ca84e70bb41398d4900c6353c004801f1f7909ce031806f0012353c00f80cb075a124c6a2827305050eb63ed85e1195201bc45d848f07590bf616882fc85ff00f43db406f9a7a353c17f806f003e00242f28d4507530b8c829406f875201bc0328d4500c221ea037cca900c634e4030806f1a820b6c15e43a9803e32a400480a505c6))) (q (ReplayFast.packedGroup 6 0x5402b836500c60a44011883904d9030602b882301820b2c41cc83924990b2e060805700c6005401183650595030641180c100ae0184010801506ca070e4548cfb043a070c0a140c180ae018c1ae80c090630d741c98e1090471444716411b80ae018c08d48059daa06a23fac31f14bd1fa62ae86bc8f8f1a1431286bc8f6319fc8a6478f82824c723adc5531d311626296845a878714b40be41fd84d2457a05fc39d25ae3b92058d0130381015e00a805706be02c40118589017e09b402b835f04a607f40e1c065038507f67f687f48163015c03180b1225e0a3a0e1c5211aa102c60e180bf0b1220140fe88c70d22015c010801506be050c49080b083fb148403281fc838701940e1852103fb4454006843c838707f440280bf118e1d6c29291130b12070c31988b7078606a48af916311610f0e3ad884d0c5a3b9415088bc83fb015c8979114838701843e38521026a0f0a05fc05706be12f42c48697017e135402b836b038620ac86180c303fa204c189878f123e22849478797121e24ac3cacf5d0dd107f62c480bf038607f23c7c06500c618ec873892b098a243a0e1c05706d60184293821f02ca04448c790c9102502fe05f853b0b1102fe2c488050f62015c1af9189102502c605f80b100ca01840e181648b131e3c293805700ca16243ca8805108626ec41d843b120a180c418835f08261fa48c68822900b0dac02b458980ae16243c7852700c2087c0b2813521ca208a3c7c82b00ae0dac7a988428b130dac42144238a4204ec67d40c184d20a4202bc05703fa0184293816b043e0194211858901823b222c4c06500c2377c6f284fb1bcd108e03284a9087903063ad81f90782018c032850309fe345c7318ebd09523ae406d912880af015c1bc88c70a4233ec088813b0846204a02bc3790eb6018402b8589102603043c78527236605aa3c7c75b06f2162402b8813018201843c781332366058a3c7c37910561d6c2c480571026030488683c081831a241cd8843073a218c70b8733071e45647678111026605bc3d880c122ee20aa060c0c1017e00842fa86191b811626869882b0a4e439467d405780c221ac08881690a2238b43ad837910d6221c03081111056058c0b4851103f2162443985690ace047c421878f00ae0f041e283a11009221e08888818a4e33ea43cc1d5040d21ce0328061198e142468b486b8eb60de4435832b09aa0184010816b02d226940fc879d033e087c8618d1b1b1a20dc7a0486b8a4e3f24415481b82820e5c98e867f067d1d6e40d886b018202c4031875a9037206c758886b00ca018c149865b239a10f2435c35f1a4220ac68c8d1d110218cc43c806501861aac443868d0876458c43984131d2621aa690cd191a3a22044ddc4b11375346668c8527105534667a98d189a3f104c3744d1d9a322c5443c869d120a0194031860321ce21ca68cc36b110d33fe2ab8cfe9a2b0acc1c44d1180a6476a127c6810702093a3c2c38d075e493c3c24d0f8a4220e2684d0db16b1341635b8cfc9a030ec43a2476186ca1d8241cc13b06ba33ec07d883899f701840b448399f4a19fc1ae839319f620e267ec62105d2093a41cc839239610347f14cfb86423e9267cc31b062a27fa67bc55b09e90eae29083aa99e7145c28a89cc8f03119c3c04cef99de06940d18dae99df00140d08d6a99d701f48c04ce98d66166a672c6b507ad33660458004999f14fc24683f6997f14742ab84f4997710042394cb9825613c265ac681196713442678032995f2af4582839d15c132b62d181e90b3532a6363859d1016166a5d6d1530f26177259bcef116ea144c5a64ae5a04a239c01c80048f1b123c6f140e181c21e323e6c07f0f990df603a8ffc810f07b41be80868c1f11943074a5f875e29761c6838294af049c0e04a5193e227d42fe89ec949307940a64a3fa6061b1a519c03913c9289603b82d10df1286635b90e8874f19fc26584cd13f60e9a403c521100d284e28e843e941f3f2c4b04a0582ea26024ecc4bf02ea41bc26f85811ead27260f3872a937b00bc00e8142934b005401089a49377019421e49a5828605a24cec0d7225126061ce90549297080484b492783da1caa492c2db05b2395248ccb7522e6263a48bc98314a62cfc8e18b7e8337041c447413983361532095c12b027200ca485d24f1e7522b60e788ac900f154c403480b81d6202a483c1cf1ba51c3601e870c855f0b6c1574903872a484247bc077264523ce23e910a90d3119443448398a4220e240fc5f7103d0036076800c91db4cfc9a748eb81724cba473c03726252366293933491af120c76948d5834236aa3d3c5530f4d1bc60d886f08dd31894374419d83d60672469c39125bd1d360ec874c919f156496e48c581b2332a45fc57924551f2631084930f9122ee3ea82929173038c66e44258a86109245ac0511e9922b60688cce914b08541ea48279f1a3ec4413849891370b04987489583da4032448c2e90c3e3702446c5151e5921f625f8ccd1fa614ca1e3d0ef078e297a43dc5211d1921de33f86772462150478d486f8a2e38ca1e3c3c71ea62922110c395060e08841eb486d861a2176313933890af12d442ac43f10931c5c21e483f8992375241cc139082a13c21e3c3c714be0dac41c83c71e9e297a41cc3c70d32297a41ad0591b7613ba406c559072a) (q (ReplayFast.packedGroup 6 0x381c268c4d10af206442a741f783ee1a9a751ce910c6638b475085ff0cc3145c28a8b3283ef1984348868d24d207dc5404ea18a2a488a74fca8d167a273c88e8aea9d372b342ff8ace83ef4374555414b8322052c0fb4e99a37e3a4e906843a9d2318cc6d34e8b8c4e16ea742caa30bfe2a82741c97716622a848c48a449d03489c5184e7f832a4a4273dc6331cf30d944bdc309052a25ec1494e71810e07b4737cf73067d206e0a0839710360cfc20a840d1255027e04f826704c6008a09ec391121e495a04fc397013e0d1409e892a80470e5c011892b067d370e10c8dc29cb70d7c09d852102da05a40f2822e9caf0c7c1c787331b820e0a47dc13b11f5394e28b8b649c8f3d4c5504e438a4236123ccd1550f310fbe19183ee9c833bbc55a4e3d9dde2aaa6eccb451bb22db2719c6b9221d360e6c18ea88c3709a430d40578542157c02b42e1843a0b82717c9e11fd22c4a714ceeb04a6268c1fd926e9c4f3bbc5574e13844a06a2708c15d02be0f42706c1710c82116a705c21b039538266a685731951381e065885d861621726fdc4130aae14746f2c01f101e37942764df584a6203a6f3c51d219a203c6f2c4cb099a375a6f1c4130a4239f42dc84cb1e5d377e2ac8f349bbb1ae42f74ddb944e0f1c2248a409bb342e44c44dd784d60994019459b82ba166a407c5db0bbe19ec4074dd3816a032425c4dcba10a3cfc25c4dc38ae2167a2ddc4130a4216ea6dfc943143a47b44ca4ac38a2e2b0a574c5170a2a2ba265ccb29032516ee97a801f0bae19ec2dd8cb89b7b16ec0954daf816e031c1174dad901605926d5c557026a087c28f88cf19ee168c1c892b503951e663cc843e9b4f12c42938da3887a10fc6cfc4930e2d2dde2ff8a4713c643145674b1b96362dda6caccb30a9d364e2a886bc9b1b006404c4987872a261a6c4c04b01324c026c3c4ef086613ca6c1c4c90aa6360609c80ff0a9935fe02781ca9afb1a1c26486809af705d477c4d6d882a10fa20dc41b1ad935e625684b5019535de2a386b30d0135ce02a828e9ae307d40654d6b892a0b8c0654d679ea6292a6b2c4c116a1358e114810c9ac342b46544d4d8a4e353c41d8d4c825b15440964d218ab2149c6908d4f1075357609a85212691356e32386450195356659b86a69a4f260c59f90b914a5203e35b84ec8c7f0d9431f43a783760e9a406c225014518fe11290bb101a203a31ec63d0c7e032a291c62d2462349c0f7866886c3148c1b04d578af61caa6aac8730fbd354622484c102ea14e21e4c5570a3e353c1e448058d0e156c40243c98c720f226a7c575017901a628f8068900b0e444024d4da662032a6a5c39b0e613526100911b0c9a0f126a3c5a51969351605a8f0a9a873c2445d4d41879628fa69fcd3f1a82119c2328d869a833ad42358d889a7f362c76084691d6d334e66983b09a7b4b2c7ad85750d8d34ee7ad93009a73404c2d14d378ac2162a69ac56106e9083e0b68169041e0532012c72b004a1b1a699cd1b0446032c073872c9a6307b492a4d2f818e1922467c55b119e1fcc09a851f043e33dc2d1859d009e1fc40584d2b871a0ebc7684d29861a279a693d23324611fd61b2878485bb0ebc655831f0fea0d7479187712482090416e8215044e1fb415b4ce3860e338a426c80f109a3482692c3af1a470d941fc484d8aea2132690c55910551f36072809a802b00543e64ceb802a33aa680c0151a0132d600a8cb4996700546594785802a1e12654c015195132e600a8cb8916b005445a43a7802a0e9a51fc015147d04ae00a812a8f9300543e447ed802a1fb268ec0152501202e00a880a912b005444a480d802a20323a2c0150e891f7e00a87de93a700544e94069802a01a2230c01508c1346e00a90468b8300542e043c9802a0f222f4c0150bd1346600a8f90800f00540034d17802a39ba052c0150149043600a810c99f700548144ce3802a40ba5d9c0151765334600a931a998f00549304cc1802a39ea1d8c015076129d600a8ddc87df00541f749fb802a472a4f3c01514e926ee00a93028bdf00542f749a5802a3c3a469c01511a5086e00a821a821f00540874931802a4b1a495c015256d12be00a84ae923f00544fd490f802a4922463c0151af122f600a8dfa916f005480d48b1802a41da450c01520d1221e00a907a910300546714223802a088a439c015198121ae00a8e0890c70054714484d802a40ca421c0151e2d032e00a80ca9077005477a4033802a00ca41cc0151dd920ae00a90d69027157c81a45c38ade270492e854a8a8b04747a8450f802a1a743228bb2884707e429443f7873a41921b9c08303810d9e32083f686c30d8478642cb88024672026c09d0f32013413c41c3802a32cc7c78032825b00542b790d11951046e09480c3802a279a060c01504c627ec2e18cb480cb08bc8ab406385e21512030c56f0b39015e398839b248a0dca011c015027a04b200ac057002a0d9c1bc801480430f6c203401580ae018c0308021002a0d94148802304d2070c28880c100ae0d940318291004609a4409825300ca044419983131085019608d805706ca018c148802304d201840b1888103f20f2c41580c30a1d008e060811b00ae0c24498836500c60a441298065002a008c487826d07260b2c2888423118e12f426f81111f660cfc668891e8597) (ReplayFast.packedGroup 6 0x940098e990817104c205444d80ae004c22685110eae180440184131b0a37d44ac8aa3150226bc5598a6b1531200e3008603004a1a7c5558b6312fe27ac8648b2102222be47548b1a8eaf11342888013092e009440184131b0a37d44d9895d150a2ae43ab8a9c900700944fc844d80ae004c2268de30c06180471e444d80ae00948f28e408817148450185ba80af004c012880300ae2dc4301840b0a2229a2205c44d1489015e009801f00ae104c8c189a30d6e09ac132880880af009400988030816180c1e3869d003e35245108a451332250c1ba80571419102e24b8a27133e2534205808b0abe201c6ed846e9007004c4a08511100629a6209918314071adc6f2480380262504501860321c2144453484132306268c35b8253100613d2534ce470a22125c86481111d5229a4729851716261d5c5a74a6b88922be2534c51713c1280e4a080250026280c2098df51d65280e4a0802513f31a845a880129283004c4fc89410c06009434e801f1a92250c7778a7f135a2ab45508a6900ae0dd24a0c02523561a74009894113f3104c4b7c79f1345250e1c68eae9283125c0128b091dde389c4d98ab906ca0eb43c28a6a8f17009491e440b8b0e292a009c96f0026250c29d8940802725bc009840b0c0238b43c5851514611e2e288801f0a1e1e2c4fc82530a2a28744ca8a1513ef0be43f1496f8816180471689f7140614544b74a03803e004c71689f713fe1444287878b23ce27e24ffc51512a527de71685110816180c300849713ee27fc7f6918904a6274459d8b0b1fd20fec2ed85b91cf927fe28a8a8e93ef38b4288801f0026125c287869d0f1604b44fc825322f63fb44fb49f98d3a007c88786b71d6127de1b189a714f62a243abc08b21e5004e00987571323145c28a8a2c8eaf004c90a80130816180450180130816180c0128eef092e28044ff899113f2446c7f489f707f6371c24483650d72372a009c40b0eae2dec009851712d5271e28b8b348027125c3008e2906261a8430190c91fda0444022811304a6271c70f8b3306ee27445a18b0b04aa2be47f484470025387e71486a10a22009434e8e1f134610b4873826f09120d6425c814501d60592714c51715152dee3ab840b16f63bbc4a94b7b8c02125c7778a6394f62a445478a8b134e1a7488d837514de157c1b287850d8e298c49ec39b257d1d5e28a840b23861d5c3008eef1c5225623abcb7b0817009449e85c71d9e1a3c24b8ec91dde0c4c7f690c9138e0114766918926de2c344ea88c301163fa412a846f07ba004e0098757081537e60128df91c5e281a6fcc0251bf23b4e7788eee9da32abc2ff8ab4927b009424b893c9beb3bbc18985111bea0cba767d18f14693b3628a89709d93281c549918d12b938be51a9093149537e65538e2f15251d461158750967f349c713493d9bf224f44cf8a2714a63b2451a493d86263fb459f825b0b9a24f48ee89d49bf32abc4d98e9b12ba37e45424ec99bf22532760cfed15252cfe59f917d13053a668f58a528a1f12cc74c850e9d67145c5534eaf9ba60ebc9188873090e42141e94e1f804a3a2a5bdc6031dde3aca236ceb71c3e125c012869f16423abc1fd8b7b0c02180c58d846c96f70094347851d003e2c742ff8b7b23d53ade2ab851d003e1a74758cca91d3315d45c0c64710752dee5c08b5b1d6e2ad258ec557163a294c5bd8aaf16ae130422485332392157c33b8ca89c3f15bc4034b519a4e2d445b8c51714952d462888517154e2dc486484c5022213047548b509a4f145c5b34b09804a1a9c3488a77154e446c4ae478b96121a3c3c586010c06387c59d478b9612349c34786a70a221a3c596856f025a154474c878a9a4f009434f8d271d612c2624b869d1bb23ae43018e2d0a2204b475e8515145e2cf44b68b091656432426084491df206942374ebd8a2a2a3275cc69d0d1e1a9c288812d165b009475a85151d3628d45a48b2d1d6f13042624eb58a2a2cfa759caa1151a280485c89569d633ac46a4c6030d4e1a445508a731a92255a758c0250d4e1a4474d8a07154e38be85c895c9bb300947458e2c9a4f38bc9a18dd90bfe349a757c51d1cfa132c8664d279a4e2d9a751c16d01fa05aa74dca930c062a32745cef10c063a82742c521087d202641c812b8a4213bc290880902553a060f981f10d8d38be74085ff148a14645174e078d221a345554977887a10fc213841887df007c4f340258c6e18cc01284b50d1e248442a402592ee0fbc31992211b5604d42908dd5107e39e484581a90cee2154012827725b215ea4bbc3ef0c66369c7458e7b07de25dc70380b71cb5381e31983ef1cf625dc7038e5a92ef18cc1f786371c0e18cc7a98977148a17fc52349778c663d4c742831307de148442a84970d1e25dc00f86a7066204447f68e2f0d7618e474d80ca9c5f0c4c8e484f509760fec33585cb1c5e438274dc3b712163ffc675816492ef18dc4bb4e07896a148442a4b77a39229124bbc3ef0a4218cc42a865707de18cc3478e7b07324c6435385171d362ddc4bb8b65162635445a7485d8766084432c80a287df18cc6d38ea30c4e18dc00f83ef0bde18e400c885d0196026495743ef9d46189c31b801f07de17bc5718639056e381c0c7c327076e063c1c543ef9d46189c31b8e7b003e17bc31c802f07de11741cc90b70aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d4910821f016100960128eef00ae3a2c205801300ae0a9c3008603003e14ec59d86471a410b861ca836505c1102e02b80250816200a20dc35f02d9102e205805708360a9a205c057054e1804301853b1675015e02b84a123061adc20984b280af102c393805703523bbc679918f1586271c18d911d21122ba4330c39b24fd17c610e839525e21d8404c44a188161c9c02b84a10826156c259d1cd1bc9128615386010816198477744718a4204ec35b8e8c88171c9c00985590816113600f8527043e1f0c09385ef14321674259872503de2e02205c727054e18040098dfb003e1f0c08890c90815108e28e8559003e3adc323882a854f0094153844d0be212842118691054e00942388dd50976359c1898eef1a4e19ac2e5832e8be3128421182a7004a007c1af881b10051286211924b08e30a9c0128ed288470a9c009868908e2108c290813b1a1e0d7c72d8d6f02da02cc07480eb20b20534149843d064617c2238c013054e0d7c23885210276343c72d816d016a03a445d447188e20094153846d21264cf2061c9fb005a030a238c01f0c1a004a153c025054e1dec012878b00260a9c2388a07026a32fc1fd84a088e31e2c0098025054e11c43bdd18f152511c609a8cf0854f149c3c58013043e15642389221026a02c620a81651ffe20d405881f3054d11c63c587f70d1e149c3bd84711ddd1fde3c58013249600943c58013003e3b3c18990b50f87156410f852702ca05b47ff927b0d7217bc2d1801901611e2e293878b0266087c2ac8397038a3ffc6b7478b8e4e007c03485630ef700940fb8757a31e4cec75a4727803e1836134860d06be0d0419e81291bb91b5e32286471a35183633e83210646231c90f45b195f617fc57f45638026158c2d845b382d63a8c44745b1802616c42d9841b8a4e180c1af85b508362bac74f89cf158a41941cd86471cad106e1af8515083516f60fc816a8b6716c429380130b6a16ca08dc35f071e046c70b45b586be08ac418915703e222a22d9c35f004a007c2d98eb50a2a3a6c5a48aef13aa44745638e170e6604a4129891f20da109c3e845b3804a229c20dd1951e5a04441fd81690876051420d45b1802637642b1c5b5003e0d7c2b1921f228e103c4954423804a0b367788e2c813b099c09b85bc80270274012801300ae4da46fd82cd0c02102e8c78a30859b015c04e802500264da46fd8ece8027004c02b85b1013a0f1c6fd840b0ac6149c3fb83fb059a22344ca8dbf143a2854224912d084628aa2d8c09d078e015c009840b0c0616c4517851d0aae288400f869d025a32a44098a3a8b631fdc1fd888c881702740128057081614742ab8a27004a0f1c00f869d025a32a44098a40881702740128a350a2a1e2a152c40b0c024c7a04ec2a50b62180c300809d00ae004c2ab80250d3e37ec509915112fe2aac1fd90c923922c8425d84c916aa2c6c3e18ef8854b015c04e851d0b62180c6fd80131ada007c6628429054a007c2ab91c910723fb413f8253051e0b8c6a642a58aae2ab453f869d054a32a44098a968b63027402b8dfb004a004c50983fb09420c4c0128dfb0d1e155c28e801f239212ec2648fed0cd6172c58e44a195722abc836825b1365027604e80570026463c93486a70a2210f46cf87f6859b08ac1b2860c813b38b428885b30b62158c04e805700260b3425089fe859b1fdc1fd843d0bc2477416684a1887a10a400f8fed04a6443c35b85a3195a08a4223c64701950b360128821104a2a4453d89a7011647b47f484470c9a128416682c926de096412a829b138a441c40f8cb08c1b1d4475181428b6716c42e385e100ae004c01286050ef61fdc1fd85b3231e25c22d9d36f23ba2a4c4608b4911862c344ea90c91fda47b408c8255088e1b322b1c26b0ac516c63ab8603115616c428a896c8b631d5c30188ab1d7a0c4c35080570a4e46244578b3d11664324088811902263fb43a8869d15d604b459584c10cd616cc2d886d70e4e098489682f9034e0684164860d0a7122ae30188ab2386462a455c025114f3bbc74d47579d72015a238cb2d054b1a74096405780260a943ab8471054a015c3018013148a33148df851714420dd42af85610f4e28ea238c2a500261d5c02b8603114e43844538511054a015c30180130a2e2a845898b65219204447548b4f087e11241fd84c108e2069429c48a7854a015c301801323163524453830701363bbc55089ad14fe022c24f85211b31229e0128cc506ca207c14942a59c5a0a944c84807a12628023ccc3af0e610a9602b8601054a1e6434883130d4e38dc28c917d12f11e66547918d12b10a966ec80570c02201c1898eef0a221e6428b8941166a229c4b588ab160e27340458fed2192094c02282550226268c1fd91ed1fd2111c32684a10dae0b248838f69053632dc152903b051232c24a0d17d1e49201e40388098a2e1454545480790120fec4038f2d12a5201e403918d1515201e02b86012172201a404c96f1bb1201e53d849f14c5200e7458eee80af004c02b8df90eaf104c7424057804a015c6b3446d96ce17fc5b640579bb2015c23680251dde14441898691219204447f68ea90b9619ac28b8d6488db0094226cf53154d015e0128b3e8027015c0098dfb08da004a205c9890bfe260a02bc013004a015c22691eb0eae18042058a4e8eaf) (ReplayFast.packedGroup 6 0x2e1c593898f16c2354457043b9877236c232fc9d915e9193e3278e0f096d16d632182b48b3f2bf45068af08b3707bc363433d8b6a0cf2097c579025d00960128269086b457c205400d801a0a521adc59b0b3d0b7631c9072804b00940fbc62d0815050641d8434825b098c65982dd123d0096012831f246e0d7c0128f210816009418f875f06be1ccc31d868f03ee0e3c131814104ce0ec470b89fb052e094c34f86a516420a9409691f312ba3ad20fbc02506be3c84205863b03ed00960a0840b06be18ec1ad80248b9f15642b790d11e2a027c018801d03850d6e1cb8133043e17cc4e140bd8a4e02f2012c40b02820d7c01282cd86b601a409d86b900fe02046738e4c825b180c3ab4025813a0d7c205863b025a381c3528025059a16c41ce9287077e09bc7dd412d813a0504205863b13c2144405e812d054a009416686030bfe3b445028b5a825b432c352865f0d1a49a42e78401150102f62b78551025a02f433b89c11ffe3dcc6b745638c76102a0a0c1410ac516c655786011555158e34786a71d4239d4778453b8a2a2b0a166c5b10c06180457b414188161a7c166835f11f627441cb855b0282158c1d3833f0a7626ca4e8c35f0d1e1a9c28889d0943b14844e8c13b013a396c4e880b30d76256a012cad50049013e02789a693c31a9c346869115561a3434891a515690ec62b785510762070a49bc61907050b36316831f246e0d7c166809d063e1ccc129838f07360e0c14b8f21126e1a3c6ac4937926e27847508eef1dba26b249bcae9210e2872166c35f144e3c843998253126e0b344f0d0870c06432c40449379d42389c1e083bf05f227841008936944f0d7c3998253013a3c843478ae9143a421c351863b0b6128763478afb0d46180431d8af6943347bc50986fc93f70e244fd86fc9427031415b89fa941b2c041658ae6940f2d2c4eb8ac9152a44745784a0381160b224ffc0ed130527ee1c181ed071127e684a86ff02c527ae13492d50cfa0d024eac5b50681274609d852102da05a40f28834939f149c35d933293934acc8ab49c7811627b24e2cad9054227b24cac9951581269e4d381c893871cb44c4cfdf1312026207dc98301f60bb414649b3867226be19181c92096269e04c80b31eb526960c68555099e11642a6499f861622ea4cacae7150e272c88e8b2491832d2c4608ac891cb10e46e988e51175262605a88ba8a7b432c29e44e389c6372426e494d887a253414a498385c60c3a4bfc61f057525e6114816a91cb03b418747e9857a079c2d947b182ea354a22ad06d08a91d1699e8b4c86b7147c1ad42df852a0b7c14840c38cfe19e419180c28c1b12f4270435b82760d6a2f9c26720f916d61908305852a0c14148445591ca2d2a1e8c7e70542219a061c68907a2020422c80c287a3341409c43b18aa247521c9cb4513a23b74576435d818a02cc07d42df85be0c3a1adc7b1067d0b7622c813881f70c3c9ad409d8b6a0d744bc80fb07a2343c16e83930ec2183404e80c300620d6c34487e919661d1433c869d067e0ec406385f308a90ec63b08dcb0762384442a474587261d146808e7108a91fa631487e888ab15dc22a43d181f60e4c1ad876112fe1b043b083d1079e085418087ec92ff190468045b58a4e16d24bdcb37169a2dfc8e38b26857b0c7c1c1838505623ffc15e816a8a6314c4465851311fd25e61ad863312f525c6065883b085210f24b7cb7516722c645b482cb16dd25ae593896b16fe25b62008b4c92d72d346668b6092bb18044f5494d891242121aec21d02660d722a7c89d1fe2033c6c5435d86ba0e4c4a683d088ab11542a7495b92b605a24acc5b307a1254e344875f063e32d24a6c33f0336058a4a1c039006e00124a0c0d70415230e2a885c291830a844eb48b381d612e234dc69b228122be2098de69157094c70248a987f611ca29ec53d1519229e0b684f102d2079482c40618aa20182450c5a50bb917ce2f98e6e91370d7c74a488d8a2e2c1a42bc4c10e11214e134835f0c1a335414a4831816e215a3c7c391119d0e9e1d3878e9007033c401411b863e046a09ecce1027920ae2a88dc2904b0ebc669481b819e226a3d6c23f0f59082606f8208837706ec40d40f981f2270a410c059220d204e65589a48e3300ec38c470b81b21c2a1f3c0f707cd200e0218d9a8bdb00ec2f647f781ba214a004c1d500111eb600d87ac8fb34ba43ec47c381c6422a104c1d504111e2e9278cc68ef7145c792472780a610622ddc2230389158e1cb92b08a77099c02983448967432c55044a1876e0ed44504471876e4b4c398444d93921b1a061c35f1256030a211c0132195102e0098904854f004c3524251844a156497680ff2601015e13f8290804b2b6c2ff8ad680270a9c30080250026015c8c78a8e80af094402b80130ac615642264251802600944048e2c8027015c92585bb08e2004a058c69d0e8a0f5c322830719a5015e01282a70c06015c75e8e2c80af015c01282a70c061804555801f00d2108c0094057854e180c72380258d221a9c012840b0026488420a801f1baa20e402b883f01620a9c30086030a2e2d8c13f8a4516ca2c4c5a78fed1df6094c14b825088171a44353802511f6015c05882a70c06007c1af881b21c2145c5b28b13169e3d0c2608ef902ea2b32058c025003e14742ab80690026)) (q (ReplayFast.packedGroup 6 0x1a241a0825304c6099c6a385d2818723ec034c02506be003404e8069018648dc31d861b02660c8c1ae8a07097a083c28890dd1329030e012806900ca027400681bb0386030c0888a07097a1d5c34e899521ba1444096841a837718ec006406986be04ec0348397246e0e9c2ad85f30646269c793406986be2874032c09d001a18cc344863b00d201941cb92ab0c3618a2034c6450d3a06ea032c025013a003431d869d06be270c52280690386167c5068995097a100486e80650a2204440b68169042e11340a684a9003225da0e1c025013a00341af8269221e268c35c83fb068a044403241bb8ade15442e189270e6105062b08b6881f7232c2988f508187030c0e180fb0376197c0a041c392e63f244be41bb81f605044ec817513022aa20a0cfc916a503ee59790db1671030e5648fc915a501963068a06801b003491d8064818348fc42a4065a4ca0304133826904c6094c0128065013a00341af8fa9026619fc33c83231baa083c1ae851105ce262422a829325e21e9483885a7066e28fa060c35f1fa20032032c62d03fa0304032800d072e0d7c012809d1f523f4409985f30cf20c8c12992650baa256c10781410a2203ec2aa86411462026406140fb86460c841cb89af2096070c0b7855f13021ec455b8fb31579030e321821b25e10306006855906be173c0998397067e0d1413389ae80cb00341af81ba801b0d7c1bc80c3057a0d7c006831f0e6609a41318e17071e1d7c012809d0d1203047948a130fde065407d833d06b60ec41da899f00c90ec6006875f06be385c15e80c30e66098c18f838f0182284c3f78f29032a1a2404e802504d203ec19e835b1cae02d4032435ba5d618dc4e9433d9c2e0c7c1c785510ade0d6c19e83b5095d03ee0b786290bea1754088896f0bba45dc4d940c18c5a003415e835f0e66099c131875f0762030c18f8e17071e1a2409480c10c320a5c012835f001a385c399825304d2044407d46198d820e0a2eec98f164e247c4fa433d8c72395a15ec33d01861574006835f0e66098c18f8e17071e28644fd85270fd20af46dd91570c8225e445e40fb81f625ec3d28fb30cc90cf6344800d06be1ccc131831f1c2e0e3c50c89fb0c321af207dc33d163e26148f989ec81870d7c790800c817b104c407400da4ca02f4061813b01f6009404e864f06be214c1ae800d04a61774288883100ca031406388bb0cb62152006c0c302760d7c04e8291060a00c43d6863720ba003421c485386be09a497083048c9f369c05e4437a51e2dca05ec09d017a009407d80c30276044442985d512f60d7447289950596283205ec0fb018604ec012809d10a602f421b40fba4ca18b407d80c3013a009409d8853017a0444327495b95822b64569928f1591193e2ea897b0cca193c472cb4716464a3c5b7466596823f245b440fb8c5a03ec061813b03fa009404e81110baa1d5c4bd86650c9f17f4327466595ba262c5ae8a05156d03ee061813b03fa009404e811106be369c3ab80fb04a60cf43d285a70cca174244dc96d164d19963d28b210bfa25b219ec5d30cca169c2708b4681f7369c04e833d0d76273c321864101f600a46a6475795fa2b644c28ab116b2429c56c872b873a2ac219bc01f0ba10b360ba8db28273149c70440c386be0de406182cd06be04e447d809d004a0cdc6d389d511ca094c288835d0bbb11544ca8401140d0d761ae8afc86c327145be433786be030c166813911f6009404e80bd0baa2654506833704a60d7420089e086bb0d845584337813a27e41a0867906420c8c173835d051a053439581630aee3514458413984d2226c1a2867f0cfa0c8c35c86bb0bba04e41f58de0859b030c04e835f004a0cdc93289eb13860b34506859f0eae275412988e50a221154200899491cb0274418841b1ade079403247579d220cda2cfcb1f16fa2b644c28d5116b10cde061809d06be0094166833706f210de4e18757141a26cc4ca8a2706c210048ce8add140a2d721b0cb7d15b244744f6433786be28ea166c0c306be00941b08a4500d228720a0c8cb1246228c48982cb1269030e1af8379018504b66d789d0818705041af809d0c5a27e421b859f025a099c33e8337018504b604e82cd03fa05041af862d13f210dc2cf826704c632cc19f86bb025a298c0b18fff0a9a33b447247b1963e2dfc1ba8b688bab2bf45738af5251e2bc22cfc09d0d120d041a2867f0cf219f419083230d720b9c67e835d051a115c0a6872b05c622c40b14437804a0b340fe814106be18b404e859f0f6217541298437166e3ecc3e4cb470a262dba21bc96b086e3ecc3d245d5813a0d0433c832105ce28c44c1828c886f1754271934b0e89050605e835f059a07f4293841b1ade08a410b909512b6053435c86bb005e246c21b81410cea32a42b986431a9905063e4864302810b361af82cd14391ec658f8ad9130a2da45ac89ed01161ec2534c6210c8641ca531cd451a85291649787b510ce1f9c4518d0711bd28ee134834119be0d1251ace0d07d605c2518c0b3016e355a096c26712361064015812c8b3f167c5824a2b93ae2c3c0458972944f29b455889b5153e42cc55d4a0d952a2d2c4eb911d159127862e9906d0b4e2e0a4e8cf110899270e4b18ae7157e2bcc6a88b02936724fc4c6898b035e26124aec39d1371247e48c8eaa8eaf) (q (ReplayFast.packedGroup 6 0x213651b929d1e5920c6143800d120a004c14c862d26d120a606b8fe11ff1204e362927e8fbf197c4d0477b9dd21a9238ac627075e0c247618ae30c7218b415b881280af1dec02b411b82362c3a317c4810fbd129e25391030b7216dc8e88438894f46fc2db91028417037c253820b05ea0efa266c05f00f211f437c42dd8c56102a027c55b1d52238467b84cd009d090616e882700aa0074120871509621ef4315862e8e2b18b4414462f90be10e216ec6850c4e18bc96d82dc8c5f090403f88290dd2231c3178e1905ba38ac9578d788c5f20a4374824100fe18bc1a087148c5f20a4313807f04821ba44638feb0c5e197473b888714ad20a60d492d0904f0904006826c8be717cc69b480f8a262a523f7c25b0fdd200690d82c68ffb04d43c7821f0e591fbe0068a088fdb04d47b647e981a628923efc0d905a64b3a3d8c47708ca3df23d6c03d204a4d6406b8e24855b0ab442f44f1907213c23d2c02d003209b21e8c3d1125d1e166778df719de357c6d2475f937a39f23abc6251bbd0eae31388e307564bd46de4733a3de1aec2a64715857218744bf92b88d97044472646a3931a04745a5469b968e04744c5465f93ae047449f464f8ab604fc688931c8c7f096c995461b896233fc3ef8dec8c3329842fe8a5a8c1b29342898a368bff3c1438a843c8beb145444645f383423f622eec05104d9062e2ac821f2071049e00c818b024e412a2e1c00d0b85027e28b809e8b8706ec2e185c58a4e18fa2e1c1bb0f82171430181bb1aba3bc42e281bb003e170c058c365043a0e54058913c8b87171c2e145d19c921742058c6c5016117162e281bb0d524c9c6ae85110c7e33ca2e2c6a90b8a06ec288863f13210e9e1ca8365074d17166ae81ba89f313e4469435f86ba0d7c7ad44f985661e2a0ddc00d037513d60178198837706ec2e284f50bfe180c00981af04a618ec7f68ab489eb06ec00985c50c7647aa0ddc8ab035f00340dd8435035e1a3c20586a51ea612ce3168b670c0218ec5b1446d8dbe01b20ddc1af086a1a3c23684b3231a07dc27a84f9003e102c86481110376155c72686770c8604e20ddc40b0376180431d8b3a89f31a3c0fb90cb09eb102c0d784350d4a18ec2d844b3886a06bc2058a010c5a432c31d936888db06bc21a89570816432c316863b05490d6622082970c410cde20a84f483771a7c75a8916835f06ec0fb81af066e180c7a98b16866f06bc0dd90cb066d06be0dd81f7081606bc7a98603086a18ec23641afa19607dc0d781bb08160d648b184b309f2080431d8ab50a2e4a3227cc63b154512ce437895486b321bc53843379ea629f20ddc1f70ac6003421a869f120a180c7689369054a1a3c8c487450aae0c4c8e484bb0b1a3fb20d7c1af0a220d6434e8336835f0d6421a81af064618cc0dd863b002506ee351869103750d661b28435035e003470385dd0a2213e425993690b620a441378358896710d40d783230bba145c25945dd886a06bc70384f90d463bbc2d845c58c5a004a0d7c1af0d3a1714288833786ca1e1404283650d3a0a546a085b313921cc20d7c00d086a06bc00986030bfe18b476889ef23fa29620d7c5c50a2e0c8c2e284f9066e00345258997148e287c4a281af01160f1c346800d100225141b285110bba282c1c692410ec217c610a81c28bbb33e43db8da91f6e28b41fd84bb1c8613c451c81110bab05d40d645cf8b4e4a5a19bc323264e0cda2e2c4350d52004c316863b0b87180c7778ed086b30c4c864835902224d1a2e0c3650456147c4e487fc81270c1c1808093019512be1a684ae81631e6405845bf86ca17c207cc05b01f116ee2ac85ba8b6b3974705459f801a419a29ec0df1051133e85d884c895f0b6c41344a9839e1b2a22ac365114911360e580ff259510de29e86a886530ca484d441b872a43c21ebc1311afd0ec625e9042874f08741eb4397828605b21c7c55b130d0d7e6c6825086bb08942ac83951b110d6e8d88bac84a308942ac82511a750d169208785036a474a1a0c417081e234a19fc2b3021d0cf62ad90b6867315e44f34337a19626aa191c3650456149c8ab89590d76353a190c4130a3a203a16fc215044e07f215ec3af071a18942db924122560f4a15dc1ef019505a60b68a4902d10a668af80128503022c4eb426996b2099e5be9035163d098e2da82ba841f00a401585c483fb4dc40e141c995a6144c56441c38c861fb20ddcaaf154217e453f4137852e04ce2208170825b275c28989e8825320ec2d1411b8a262c62032c065152903ee8e28b4081871a5c3498ab6813f145459a409d96e6144c5a5406996d226141008afc80cb144c554405792fa144c4b940258dd2004a006c00d0d3a009418f838f0ebe0d7c08d92370be6385c01885bf0c76254c50c404f8392013c9054025801a1a6c1af8025072e01a42aa8299013e00bc267812f029a003400e813302c6191c322904b0366382a012c00d0c66030c0328025013a003434e806906be06ec0968111025204dc07d85c100ae19fc19083391256070c1ae8a07084e25344ca8511238d070e88789a30d6e24c46c0405780d20d7c0068689196a098c02b412d804a030c0dd809d00ca003434e806906be28ec1ae8a0713f22654012809d001a100409683230386094c8a7843683870a4416f8295050202cc7848d0c825b) (ReplayFast.packedGroup 6 0x51c71088b11cb233d42f98e670f420b141608e3b1caa370430f82ab08ee3992102c0010be6399c2338e65199e31048288896828f33d401b81471cd200042f98e670b0a279436f86e30dce1bac390876f115a37fc29f8e610a82119c10245418be6399c06680b32082023c2518db508ee1a6a29fccf5028e39a401b89e50dce1dbc36f86eb0be6399c2c28001016611ac7d187b120821f62283c0ff1b690f360d1852d02ff1bf46ff414780020f3405780b7016a051c73180211c4222c414940219aea33d401b85f31cce11e428880cd03f2247407786ed0e261c7c3b2876d05e2239c36e80211cc205fc25188ad08ce12a66ff8205a5fe39920bfc0730be6399c23c805f019a15f478f852d0952119c73285431bfe068c0e7820502fe14343bc44a9819a02cc820808f11e61f62010c8e70dbe1c8c01b846b20823d4401043cd81c633d47108ff90002038c71080e51cb21b943a183cd1e960cf21e6c0e51cb217cc4728e66828f051c17fc5071ae9051e62080b7000210bc17f8e5901d2388467a891f028e1afc93141479cc217cc733846b1cda000406680b318820f346678e6508ee128c2be8f1f06f218ec2968541002637fc82c8a870952051c6e842ff800210bc73085f31cce020c62080b71cda0bc43268cf501de165478882ff1cca33b429f83cc855717cc73380cd1cda239c3269026800300042f98e671cd6160c71080e90525000673580011cc6141c6ba87751c4204144638e64820b33d401b85f31cce11ec86f80e91cb233d42f98e6708f602dc235878d1cc239541f5845d0c16041448e8736820b0b04168805f055640041188e3b1a2e24743f481db03be37fc0828dd08eeb1dd467a478d88d61e341f58e608eeb07542f98e6708f6033405b891d0eda1dd4251846708d63994730856d122f14b486743339f5a0cca472c64d1cd90006735800111ca39941f889171aea039449149179cd6000448b8cf492473964168878d1ca9247e3b6891d9f5a239a48bc8e51cca029c2f98e6708f6239c36e87731e0a14b42b648e58be6399c23d87690eda3eb44728e5901ca0ccc6ba48e59ca233d23b4c5f31cce033425184671aea03944728e58800317cc7338e6b08f622346ba80e501c639644728cf51c4217cc73380cd00b21db43b48fad00120004812488d8be6399c735847b019a01cc4468dd100b6077c3bc8769094611ac73084ff11f710bc734488d8be6399c735847b019a02dc05a80af111a388443f8cf51cb200dc81286e70ede239640e8e6c918f33d401b85f31cce11ec9a9488d80e617cc7338e6b111a002402c8cf4911b033436e8e8f19e91f666da869b9cca03fe0cf81a31bfe03fc89846678f4201041608e3b112239522f9c0ed05250f960ea81d31cd60cf63628e5e8667239c67a432197ca1af217bc4bb0a9a061a179d18514c108de2058b0315760e7456f4173846e05cc0068a5b0d36432455b417393e20ccc580832105f22e140b9833d16f105ce1998b0113e20c8417c82f705e6003452d8237131624741bb9111065e0cd433381110ba60fec3ad8b5d197e2dbc77085f31fb211dc232817320050c8600689f106662c0411b898b16461f8c129911116f20f14100832116dd08de1f28b85066608dc5b78b0113e20be489c8b2287cb08dc3ec8add056318b40d44237911a231c4728b5d073613041998b010fb22b741c8819f123a0ddc4918ab701860e8c18983e5070a0e0c328816f11f60ac419882370222157c3208d3291f72e0c77c8b2287cb231c1998b01156e0e8c1cd80c311ca2d7426087d9033e24741bb86790d8e157c11bc313226e0cc429983e5065e14d411b804524e923961cd87d915ba26c471f48c786662c0419588e516f20f040fc88c7170a444419786670ba633fc8a548c78666231c58048e586662c042ac87d915ba0e4485b8b85118f41944f848ab87361b1c2af858b114f0ef432947d993e2003452d833316023ee405f8ab68f930bc432945c586ea14443ec433d92460eaa199ce790b8a0cf44c5832316de27c455b8b851646022c24f800d14b60c4c3e4836516f24444199811108e614841fd88a68f93378c2e2c88d168e0cf4191869b0f923d42030c52700c10cf62e2833c8eaf1a143ab433d93e22adc0068a5b06260cf45c181a915ba19863309088867b0cf459188ab16f21a1431287c1170a2dbc1ca90f10f9234d45ae48ab93e2003452d91fd156d0cf64f8800d14b62adc455833d001a296c1968ab6867b156c4f8800d14b62c8c5b78395156e2e0c0d48add054237140b790c923fa04445bc833d009e07145c2851103f24a32455d1fd16f104ce14b81330a7122360068a5a8e5f035c397420d81ae0832429c95f023a2a52418c11d22fd092e2438d708493214c418800d06d6296c143836510620b9c006915f078e16ac50d82470492092c57192d513421ae453082f90c220efc54192c490a720c4006885306d621be30c8a5490a73a441b588530f9e092c124803107360034316883106ca286c52a8a4d1e8a253c31b845d145229341e386c50d82438c5218d7d254628dc94e860d2269214e006862d078e20c4748885322ea29545148a4d05da0a0c0188de121c6290c3d38a37253a18347964853801a18b41e3801f10620dac52a800d1452157c173827d10a6368c6bc90350af2290a429c5110a42)))) (q (q (ReplayFast.packedGroup 6 0x1c8406f858308f61d2c7be819f032d02ae248842503de399418f857a80134d6436f87230dba1c1c00f803d1cc6074402c80df188201d407b8f310d2e02ac004877908ee39941fa83f104161b34118803300a204c471d81972285082e1ef850a81574d6436e87071e621b9c3b786e30e4200f40e88001059e02ac1268e5f0416160c73584911ae1093600083a125e6067c0d1817e8413057471081531ba2074467a80591cce037c23c85090a0a39ac736801f041237fc03a82430dda1c4c37c824f1cb209346ba81a3261a4124299424f80020b544358e5e849b33d402c815d1c42054c6e881d11cce037c2848e6b041237fc03a847904861be41488ff90dba1c1c79882f103a23f3c0cf88831051090e80b8cf4841339b467a842503de399480b801f000213341678205892a032a0cbc00108d605fe7638d74828f3eb47e24143801a1e4a09dc521028610f42908f0d026a04ec7368143022200040a3908308261ba47638f05002634fc9098a28828f14840a1843f026a04ec73685210286399c00084e709d6103466e8d7510be33d447386e30ea6007c73484d5000210a40a38e6b0afe146c0dd8b771541051e4e481e9088d050e00090fb091212e2083ce7705210406000908a81d3249446840af910e0a4a053c01f1cd9021e171848f1b6d01560ab8dd0808311ec4dd8e6a800f119c251400185fe001c73580011c4217cc733858308f6033402a84a30ed61bac020808f006e33d2020c0871b6a000471080410166067c0d1817e80ab17cc733846b00aa3982043c5f31cce001c73580011c42160c23d80cd007e069c0578e6100aa1bcc0474055808217cc73380b708ce029a000c0071cd6000405b80b3016a22040748d751cb201546da80870e260404160824f1caa37fc0ed824d056a069407a906a8203021c37680b3016a02dc4408d7519ea01042f98e67083e1e0473080a7a19e3992043c0b3016a02dc44083331ae9015602080071cd61bc46ff81db0002015412180b3016a02dc4408d7500e633d401b80e91cb217cc73380071cd611ec2a782d505a2397c72a837b0569015605980b5016e22046ba807319ea00dc0748e590be6399c0038e6b08f6033471d88e70a9e0b1436f82d10dd639543c080910f1a3992020c52d008201546ff80871aea068c0d28e211b6a03a405380510519029e000852d008201546ff80871aea06946da8101000e179c0a140878a5a01546ff8041033e038c71081a1264a36d202ac041033e17cc73380071cd611ec00080b30216021c0cb8e5f0702078472a80551aea03940718cf51cb2388447b8583077a1c844a04055800201040cf810b0166065c1c08e5500ee021c72f8925000e39ac0f08cf50be6399c0038e6b08f600dc44e40418be6399c0038e6b008235d402a8e2119ea029c2bf8e69020e055c6e88205261a051c6ff4205923a1c4a0a3c0e91cb233d41278f40820f001c73581db03be37fc082cfff1ba1029e02a8e21008235d40038e6b020e029c44688c71cc604147324107819a17cc73380071cd611ec0208d7500aa38840748e59015e398400081071ba2066c72f82d5028d041e0038e6b0a1213fc47d8e62815f11ac3798fa280ab001c73581d50be6399c2c180cd040e001c73581d50be6399c2c1847b0e36014e3b9856c808317cc73380071cd6000406680e501c633d472c8e2100b2160c020819b1cbe0f541de82d504121c6c13986cf10e101062f98e67000e39ac0718e210b0603346e8874b0e3e3eb41024007800217cc73380cd0082388402a80071cc233d43d6803d0dba1b7c371904f0dd61c840838dff015e3e8c03382071aea15f40728f1f1cb214b41de817d1cbe03dc02940af815e0bfa083c0071cc217cc0208cf50f5a1b743b181070002399c059810b033242ac15540af800e39842f9804119ea1eb436e8763020e38840008e670166068c0578dff1cca042c0cc831f8a5a4492083c19f000e39842f98e6719ea37ac17f4007800e33d202ac1d303a2397c029c19b1ba1001e0208e210be6399c05980531ba207440038e690b0a081437186e70e421dbc8a280551cca0bfc057c1a70a0d01562f98e6708ee1da2010c9071bfd001e0208e2100a637440e88059000217cc73380cd085e398c23c802101ca39647fc8fad144a3954126805500f201d47328dff0216001a02ac33d008238842178e630042039472c85f31cce11e402c87f70dba0812029c0010166041c0a640418a7e398405780b7016a22c472c80b3110235d467a80010cf219fc2f98e671882239c36e8fb50082119c73283eb069e2ca46ff860b00aa3d040d28db50202014c01988b5049a38ec8008e5480ab000405a80af058a0b0471d8e550486015448782b48083239c36f86eb006e000433c867f019a02d40578c410f42010404782c1049e38ec0cf8e551bfe090c02a859f056a06944878411063e26f46da453f815e02dc05a88b11cb202cc4408d7519ea000433c867f0be6399c0668c4108d614fc6ff8deb0f4206941628db51c76040402888b50b3e0f642e391008a7f02cc05a80b7110235d42f98e6708d602bc4588e5919ea093c3d042ab8a5a0aaa127c0010cfa19e433f80b518820b0412742aba24a3992127c24f1ca908167fc8cf48287067c0068142828f33d401b8073019a3fc2000c2ff040a02bc05b8001016a) (q (ReplayFast.packedGroup 6 0xfc67a81b11cca406482441b199ea14441278e6701aa010c6da803f010610bc7318ae50dba1b7c8278f6b024606c471082411cd6142402a4241808603540418ae507d602042ca8fc7084a09020d8ce67008636d412783fb03b206c4735857d084a333446a8dfe849f399c7308deb19e9093604088e71e0a0d3c120c52d02a637fa0ecc0431b6a069c2c181b082a7010c6da81a501ea1b7436f904f0dd6054c0be416b808636d46ff81a519ea033c01c805901ea01d40008e611bd61c0c7338e69090610c42cc84b91cc60f6c7a088e70dba1b7c82786c90dd608c40a9817d02f614b41b6829d127218c415a8e5482a7010c6da81a50002076c0ec8e6b1cbe123445e888702a5041667a82411cc6010c6da80d7049a1b8c390816b033e069c6ba88e90a8639ac284810482d7120c000828d0972196c1f2816b1cb2346406e824e851b15f42c9820703aa39aa126c043146636d2120c0431b6a33d401c80d711de33d406b80431b6a37fc0e781a10882081c7708906828f010c6da81a11cd2051c67a4197839e00040b58d1882ff3c14731416b85c60bbc72c80dd1cbd051e0218db5039e3a9473380d70e063984780852d120d05162968f00828707e4021917881bb03748154131803e000440e83a91cb1029e0218db503e607a40f78dd11c4237fc0d0874a811f4d6436987b0808709340008043000e3b1c6ba86e30e42023c6e8857d029e38844568fff1bfd023e04780a7028e398a047c1450262023c0b541318262398402180070002050c73585971cce065c67a824102fd050e0478142849b33d4021824c81ff00f44f240a7811e39a40988e61008600047638d75014e399423480ff1ba233d440188e70dba13ec3b1814f1cd623cc71081f3079903fe04785031cd1029e00080431d8e35d40478e69014e023c734804319ea13ec7358cc301fd093e0f68e5e8263023c73480070262398c1278e6709f639ac2cb89c8849f04c4047849708790936473828d1ae904c667a8131085a399a098c1311aea00dc0a383e9000e15f447386e70ede09042338e650102122c78291bf049a164432584970afa0004736881d1cb20b8c065882b13050936000847b1cd615c431e905c8483239c373876f0dc61c8436f86eb019e010c003857d094611ec23b8e6b1cca42ac04086671bfe396445680411c41051e62083f4826300040218ec6811f149c0034043811e39840218d75037238840db8dff039e001c0cf857d19ea035c0a3408f808635d495a8cf5008635d40dc8e21036e37fc0e780070afa067c73380df0efd010e003819f0afa010c7308cf5011e38840988e670363033c473824d0dc639ac3908878826304c46ff808f1c4233d40218e61000e06c4105c4331cd106c603e80cf033e15f400088e70dbe1b8c3758721040e36440e98e6b1cbe121c44a886302a7395440d8e588263023c7108cf5000e15f4456891d0e3d023e0218e61033e001c0d88dff049e023c2cb8599028639aa047ccf51cce075c01b800911ce119c36e8e65209e4c3429686e08087001c02180d10261010e00380431cd2054c6e8819f0afa33d46f58e670b323884047874a82a7010c0a94147840e023e0a3871e8087010c6e8808f19ea03fe6ff80070afa239c3718721115a053c710408f808637440f58dba8087144427f8e6b000e010c0cf857d01fe023c37787210e9604c610f8e2081ff05142358e670b2e05aa004c8e7019e373a003c00701fe120c00084b9026235d4004819f19ea3d0432d8e59058a0b0471d82411ca904ee4c8860c826338740034009800e03fc2418009000204c401680190522003425c84a704d904c609d8291001a454a07fc0ff0262054e0a98e688263001c0988e1d1ae904c6736801f01fe0024288843b19ea398473283dd000e200c06784690f4244042e385cd1c7601440a788271c4239540d182c11bfe39640f582e30f0d03fe6e88e65026203fc7344131800e10c4731805b0a1204c4735415d890e00f400f805b0002035c0e892f31f8a1b7482787790d8a0b3c72f80cb073e07bc8188dfe8263001c24384311cc611f40048e6119ea00f403c800101fa1b743628e5f02ba38843fb8e590cb612e207fce6d003e374400480070276144427f8e6b01fe05ac439800d0c8e1d7a07fccf50a2239940048e61033e200c6ba81b902d503f60368cf48013001c219842d1cd2398c00480a78a063742004c007029e10b473184331cd213ec4e48e6a800f029c004843d1cce04c47308007001239a42c28e2101fa39ac0f480010922356c38b4007800e053c6e880fd1cd6001c0f481311cc2002473480010a06398c1f4870f1cda007c6ad40079cce388406f80fd1cd604c4730800919ea082c1468d7511ce09340b586e703e61dbc07f8e6508ee001a146c0011d8d082e67a8e671c4203f473581311cc2067c126820b1ae9093606f88e70dbe1b8c3758721209222b4254420b833e33d40048e691cce06dc6ff81cf1a2503f60048e691cce03f40cf8cf504160934710420b8416093e0a78dd0849b0754689420b8012050e27f8e6881fb002473480fd1c42053c27f8dd081fb00242de81311cc204ec07e8142841333d47d6935882630fec21f80099cce14440ae81531c4233d46e882091cc610bc7308e6d26b21b743b181311cd602ac0048dfe82634d64373876f0dc6) (ReplayFast.packedGroup 6 0x374401f8e651cc600247108001002a399c0108e6108d235d403d85091cd6121c2cb88730972386418140219ba200547338e630a06082a00ac03f1cca119c2328d7502023982004c0150012398200ac03f1cca00540108e670b06023c67a4009804200246ba80151cce160c06f81d50002090c38f8041040d008600a81d5007e39940218db5010e3984023802100de10c467a8e6301ae40947d684cc80df00fc73280871cc200540218db51cd2026c6ff8fff00dd026e07a81a10a5e373489188d4804333d416780150142398c2848dd1013600847368e59003e0292050c001086212147348e6d09fe007c6e880cb004300fc73281eb1c6a008204dc00105aa0b4472f8e5500fe02b2043c09b1bfe01f404381eb19ea00fc7328015008636d400080590072035c81286dd04720b3c24480ca810f00546e88509010d026e00a803f1cca010c6da852f014d01be02181f902cd005600a81f9008605b202dc0f51bfd01567a587f70e79005600a8e6a8083067c66e4009808636d40d38008802b015401f8e650082398c23e805f008636d400084331cce33d473680df0072409400f82430dba1c4c383886b1cbe074c4278e55002a07bc0f98dff1ba203d40d086f525e63b940a44055807e39940208e6308fa017c03c80431b6a00047308055090e33d473680d71f8a007c36e83e50ef20b3c06581ef03e637fc6e881a102b90156020843880a7007c000864d1ad63962020c03f1cca01e40218db5085e398402383dd0862399c06f847708ca33d4736808f26b244042be86dd0dce173482787630ede38ec22880ab01c2182c6ff8e59247203d40e786f51fe220841518e54807f010c6da803f008238840298d75034e002421880531aea010471080431b6a069c0048105007d014e0208e21013639840218db50002015473380df00de031c23a848d1cd6016c0ea8583040e067c0d080971bfe33d400c935900a60662037c06f008238840218db50142398c78290910a5a37fc053c90719e9028667a80551cce026c730806f0abe010471080431b6a11049ac86dd209e02842be84251bfe03d40e781a11dbe05f2050c0551cce026c73093590dc61c8423c805f00de010471080df0102010c6da8001014e032c16780a11bfe150c0e1845e814301d40e781a10e5d01be0208e2100aa399c06f809b1cc20004735847b03aa160c02d8207033e025c67a801d26b2116c029c6dd0a5a014a02dc09b1cc2082438f40558082388401f84310209010601f80011882016c6ba80410906166425c8055018a120c04086570bd206f48f0845c80ab00fc02084830862398c040800108c236dc73585091ba1010604d8e61007e02040008e6719ea016406d93590dba413c03780551cc6122c1f881571ba20104065846119d607340f38e6b1bfe423472f847b06fa24941d2861f030214b42314041810200fc73380551cc6122c0ab8dd10136398467a93591f5a03147338cf501b6016400080af1cbe07741498041116e213c72a4055807e015423c803f0136398467a93591f5a036c02c80010a1239ac2ca842508c237fc167807503ae1be2037c0431b6a03cc02a405b8136016c040816a80b700fc0ab8dd100de39ac02d80a10a12398a050c431007d016e01f81571ba201bc73581df008636d402d80730136398402380011cce0354284847b1cc6122c67582cf1ebe03f204dc03f008636d40808d75085e398c04d8009034e06947108dff02ae3744284806f1cd5026e219803f813639ac01f8d750882041c090409b891a010c6da80d11bfe03d401f8d751cd200040988e61013602640cf801d19ea3734381845b0e0202842968eda826300fc0808d7481a339a40688e6b0a8604c46e8850302fd04c60688e6b007e35d47538cc281a30344733844119ea036c09040d1807e35d48aa8001007e35d40688e6b088206cc7108cf501ae0482068c0810a8607bc0e18950807f39a40218db50002020c01f81311c4203440d38191001239ac0a18dff0a8607bc7808d191cc2136c0a28dd11be615f421241458a86120c661819d08be0e44396862d1ba5050e0988e21032239ac0218db5034e002473480f5039e050c0f981450e0a37340a38e610e3a3c047bc83c2828b1c7c0cb41319cd202040218db519ea033c47381311bfe06943818153001205147304131888204c4735854304ee11040988e6b03b2398c004819f198606c46e841d9888204c47358cf507e209320d8c5091cd6150c855802f1f8d0646220813199ea033c090410799ea03640838e58824339940908191026210fa0c8c48f1cc904c609090cf0a5a33d47348e67008636d401c902509fe374401086e70ede15fc23d843d026239b2010c0431b6a07940f580211c410486734812109fe37442418001097239a402184fb1cc646fc0b68081000218c46db41219cd202040218db519ea000427f8dd109f6398c8df8f0519da14b47ff8dff120e18f410b8e20810f10b47314009852633d412780431b6a048407a8dff00fa03cc6e88e67007e000400484671cca0fac1a78e6b03b2021c7104121836210f40218db5007e093c1208cf511ce1b7c7b581210656048c26a86dd209e0fac040848b1e0a0a443e282930a5a010c6da800105c6032c0e68dd7217e06446ff4241808636d401f8e671cca119c0048cf48363399c06a80431b6a))) (q (ReplayFast.packedGroup 6 0x90e8658a968483170c9014239801a43bc521823921de0034521868f001a43bc3528a428473003400986010c7628f2114c675043312f47ae9102842f085c16182c518a1085e61482c11855084632585e10c56004c303420b8aee4daa104c487057504560308b6880ef268c0b940739452253c04589a080e301dc039883d00e23a447a9882c80e701cc3168071022a0ddc8b1800d1212038402141158c7601ca03bc0770d1e01c203bc0710d4a004c300863b06ed01d67628cb880e7102c038c0710a563a74038c20900e2222403b87b300ea01cc0d68d69022223f441788c91c72085a03bd0ef0fca0454038888900e601dc42c8e9112650456877884521de085c87787e521de01d403b8211035243bc7f691fd04a6457c48840799f8234e2038c071022a085c195853700f20e341054079843201c403a80790d7a364c2ab88dd1a5a232210cc6b10d0e1ad446482190f6601c403a807900e638e4696881511ba1a246c942198fca08a44968219001a205403a92c9075e2192114c7e500e21d5c488800d102a47f4422421980e22034178807300ee0b243f242099c2a2372038c219041201c411488dc80e30034038836904521fec68e889910a108a603c8ee08433082403a80791c06233210bc00d102908466e288648413003435688150412082e44c8864841300341c683af10ee08243d9818d1f120e1c30f86688413205403a80730a6e4c6471c88c8840b102c1028f5322c618ec4f14205840a082412d929e8413003434f82090026180c316815284131aa428b8205801a041c0fb93270c0647f455341eb94aa28dc94e84e283cf0fe403083b306bd014e0298225248106760ce810683c7478c08341dd8f1613d41c341818d4a06047f69368811f00342ae808e83b33ee456441d7860e240a051c211014506f65eb86bc836707a410241b180ba4aa20d3c7a31cf906964438a3e833b3f2c074419b871a0f3c91c930914b9065e2ad858b0b0e07e428881cb19ee064604188a883033b4430185b082ff1d149a0934c82fb180c0b9416d9f7203a20b5cfbf03423f2a0b4c2d1046a417a06ec1d301b9059e0308d3c82bb156c3f640c38d1e030a0a9c04314c1053603f833e828f1ae449b4145858a467a0a1cfed04a60a643524131a68a457a090d2010f9a0a3a043c0870bdd041e08390ef1499041e2b18a470d1a041c525862d054d041e2b18b15148d04168f9835923d9040612d91f081fb0f5445282271ab503d648c83c5160903a653380e91dde03d2074c0e90a2203f474e8ad281fb108c53340e981fa03a468f8acc81d303d40748ad1001a282c3019327136d03f629d80f481d303a456690ef15a60b748b18ace81d303a407ad0ef15a503a6533800d141603868f3843481a325844b1898f129e26344c2863f127d018603086450ade18ec461873103da4344323883b1ac614a2030c0d100c1037e4da895d137d0356067900f15c90346868856f0aa2034436386770a8e270467681e30452070c06a85991d2503562b7855110e90346868855105de1b0409c405b80b6143c2d140af906e467a02fc05f136902ae2ef85d70b72375a053c33b22a502867dc8ade813f1b1c0cd8680813b155c8dd409b90a6282204bc6bb07060e1c1938754811f0e6485b4087805a39fa037c6bd0ce60e0a02fc7ef1561016e11682191ab5014e34281a9068a18947444047957a17f455840439d9e359c0208a531b5606ea020c68f08260094352403f8052005c1364027806200741364023a6d221ba010c09f013900564e690ef001a28b459c840b151647f41968b308013418c47340018012388401080011cc200542168e67007e399423387c31ae9008667a80431b6a00e400a80011cc210b473380db204a1b9c3b7803f1cca11dc73680211cd2002471084a3094a15fc73581e900a500060218db519ea00e423680431b6a008473484db19ea00fc73283dd007239b438c8e3b0012388400087231ed6101c2348d7523d2067c0d9805b1b9900860218db519ea00e400a80091c4200fc7328079000210c42178e671cda398406d9359011e119400f83dd22021b7437385cd0ec61dbc71d8869224a0384305852d1cb248e47798493021a39ac72f856501d100560048e21002a398c0218021004639a427d8e6b008e009c73382771d523c3402b80091c4207940218db5000205347ff80191bfe069404b8d74804f398c0118e69002a0024710802119ea010c6da803903ca13dc280803f1cca0f8423e805f00f2036c01390250a261b7436f87591ed6485c0a680f10d92010409240479cc6008c73484fb1cd600840048e21007e399423e857d0b2e399c67a80278012388401f8e65008636d401c80db011e409473086e70ede128c23388b91ae9008e0048e2102ae0052010c0091c4200540ab8043004200640b440219cc639a427d8e6b00420024710801503ca00fc0219059029a3ffc470802d004e00bc0788023008e15542a640479cd213ec73584f70a0233d40218db5007200fc73283e100be0024710807904ee3c34733813b01b6409436e87590d92485c020c5af062e19aa010c00926aa388200accf5002a374473185090a0639ac73480091c4216540f480431b6a00e401f8e651cc6008473380db204a1b743b188f30a5a48ca010c0091c4216540f48001090e12e41f78e6c802b) (q (ReplayFast.packedGroup 6 0x2b6412d8a10807f0b7c042837902e618b400680a3007e1dc414a829304a608fc39f916b011227b47d989f4807f028c1bc8085001a0c1c18083cb007e392c9888d410cee19e414887290506297c00d802d036a02641b78d8f137100fe051800d004e00fc180885f1d7e19044dd887f1d9614246f440a381460c1c00f85f0836b33ac972844f036a082a10ad16b0bba0012051c62d001a08ac1498295047e1f540648dd3004e3c0c82e8438810b093c0518685010a003421a8215081618942db8a6906ce0ca412282631c190c267518396849f0854051840b0c4a19d4042824f0869085605182bd0815028e051840a8297039c0a540a39ea6170c0518aa10d2212cc35241d79d421a9a0a5c395089a4c02051c14b03ae03141d980a31046133a0ebc14b010a348c1d7835f04a2039c34789211031052e205800d0b8606bc129863b1c0e39e40c0412f9c0e1a92042c1f7025e021400681af04a6102c31d814a825f204c0eb840b025e0e543b0412f8c821abc5d98677025e070a0ebc40b0c76003404281af0c5a094c0a5c5c31c0e0602049c3650126490c920408783ae070a042c087010a0ebc67088770d6e22fc105809386ca338c3b84087810a0ebc670838d057a021a042c563061210d41328365010a17bc20585b714d20b9c22b8293012615e41d9821502950af616f82bc861318942054303843a16cc89e4145828a0cd217fc69307610b7631b932d13cd06560ca8d94859f08240f7884282db05b408342c3872213e2055c0ab058629bc00680e114290b0e8778af115d60b0c5778603219629ba161c1f7015743bc57840758c5a102c0068e9101fa05cc03a8a9514122aec2d580c3097a3d44821809b035229b203ac62700ea3cb41fd86370bbe094c006862d08163a4457187bd1fda041c1e38a1b102e02ac25e8797063628440d4818f129e274c8e7911a80eb03f4006862d08163a443138ae3002a076451b89d716962bc496a83130b561e5c33d867d1992061c56481a900ea1ccc4b98a2b23e90aee0f7838a8473074c16a80dd0e4208e215acb7313d24b3407440fd8c4e460c6f1409f84a628dc56487db0222005418a80fd169618ec0b98fb3168216dc3128a690882027c89e897315f22c3a04fc5b70d0a0b7c36286c102c64b0c04f40fd9196335c84492cd02e60e6c17880fc83b3003451b82531d220ad44b9862d0352076215ace91002a003415a8af1161e18b41298a3713ae3ee456487d71e8a0e6c4b3832f02de0c441c542b58c6605cc38a862d1182496c5a541b18d0a0d6a038c071036101560388054856301c4385427380e209ca155c07111390a9e038853c81f301c407c42a380e23dd2146c0711fe109de038841c849b01c43ee424380e21b52120c0710d9908e603886fa83fb01c43bc41ab80e21b420cdc1a107cd04ce0ba81331b89014e24f8aa48027004c029809721de2d8204bc62d0026014c04b819b21de00345218b5f16b2277c12d81ab096207f42908ded0ae618cc42a41fd9622453c59741ab8d6e2d7c588800d1486277c12d85a916a64a3c59785210ba60fec27684cb0c6639f20cdc01300a6025c8778b5911be066c30d8b5f001a2c440fe8a430356096c4ef41ab91be197425a89e7092e186c319817303562b2c0068fb9148506ae3498b530b520034521880512ea08b45798f6721b2174c88d820108d2162c0d584fb1e8a3fb43a485ea845b490c87a41fd96be003452182f113be096c96687e3159620144ba419b8c66369c5a98b2f0a264a6a04bc0970c5a3a440cd86750d32440c471818716a60fec8c98b2e83373a44006819b0c6643b45218b5302e6277c5af8af30b560eac5978cc9159606a44ba8b1103bb022c8d0419ba1de237a04bc097010a21b44f3863710da20941848454812f189c74886851d120ac42ae85230cea238a029c0530d1e102c31d862d16b63f0c5ab4053886a094c006840b0c5a29047f68a9c802708e487780530026066c0ee8af3012e08b40fe81710dc21ba20fec17316be16ac0fe88df115e1a4c0c39137153d08b63f089df052e0be41168625100108b614b817324b62d7a04bcaf313be1a7431d864703fa4a2c04b8dc1056e342c47841fd93be2d4c0d48e4f12e9025e323869d11be1b1c2ba80970271077687789df03fa08e20cdc23903360774205863b01c208b20cdc2390336276c21a82531fda26a20cdc6031209004e87782390336004c4ef81fda40a2d620cdd0ef0472004c0cd81dd9276090a0cdc9db0816458c31d89dc8027004c21a89df15962bcc17c92fb153d004e129801313be2b2c57982f9259a0a745af4053847243bc120824d03360d94029419b83ba277c4ba819b22be02f43348b1123f22cba0cdc38d075e496492181fd06ca066a0eec3af071a10d4129826504d64964921827703ba07f415b8fed0c8e08b658a8a9883fb490c3428d1f0c4a3a242ae822d03f909de65583410dd2384a126c241049a09dc009c43504a6004c3bd427793be2b2c13b915f16be0c54330427784a64ab2126c241049a2b2c4ba827705190a7631285b7049f093c374428d862a02f48be8b2e817b148405e427791be094c132826b0fb6044408e8b2f0a42104c278424d848210d4129824c8027004c01286250b6e093e3708a68849b3ee47f68a64848309045ac82438486004c300863b16a9) (ReplayFast.packedGroup 6 0x2a320a1c085081606bc12980611d2207643bd80250d4218ec51a829702860e4c3008a92841700a400b937104d907663cf81ae825f06ec097409f832a463c04f4195807e0c8c01f8061001a1a640d381951436076452a8e9102a6268417c915f04a60b1c3748297146907660d3800d0d3228a434e8173032a027c2e3862d00461eda0d3c1a7013e14546ce81a7832a069c8af8699007e01840ca81a70c4a3a440c3809f001a19b412986e9053a0fec51a92db057a0a5c27082f30cbe3b743df41a7832a18b434c869d02e6027c0d38ab1157a17f43db8a86834f076404f803f00c2004c34c81870d3a05cc34583130416069c5bf890d15fa44dc198917d0b5a16bc08f8117130a149c1218fed0ab2087c7bf859d13da157c89680bf0dea3d220d3c7b70bfa069a105d1a3163d0766191803e832b102c0ca41a796fe2af48fe89f4832b00fc7488061001a1a6434e8173030e06545c38153220a2af20cac1950d3227cc34c803f00c2061c34e81730d1601840ec81a70b5644da0ecc061001a07645214195807e018434c869d02e600340ca8a43078e076674b8a28832b00fc03086990d3a05cc0ca8363034f2a7c74b8a86832b00fc0308699030e1a740b9809f0cf20c4c3cb83230a4e2c0c832917d06620e6c11b898d022237bc328821f03121eaa04fc03f00c2003434c869d032a05cc5978a37152a027c5a585ab24e5027e04f8699032a2a54006832d146d065601f809f1d220184006869d0d160214205843504a61a940128a35052e0e4c3008ec10085027e01f8061001a1a6434e868b013e05cc0c38a37152a468c5a0409f88161a2c352869d0d3218b40bf403f813e00fc6ce40a1893a102204fc1950d3200fc0508a9515522a1c0d38abd136a027c0298a78813f1a649478ab10cea3cb41fd85db04d63d4404f81110b7d069e34c8a87251e08a455840a18d3200fc05080151632069c8e08b68834f028434c869d02e6065400a84bd220a2dcc31286750bae0fec11540a1832a1a6433a80a1041607645a081a71fda0652051c0a321e9082e050803f0cea086410582450d321a740b984bd032a0c4c11584010f2e2c92122c62d0141082e34c819501420c4c34e862d097a05cc3cb8b7c81430654105803f0142091425e869906261a740b9868b049e098c13291c116fd099625e83130a5a4a3c4868ad909ba3d44946866b230e100c1fe8111022e16bc4c282430aaa3dfc17088d513022bf2131cfb7163d093e34c88f5049e15144b4424fa51e46444c242458d322d0458786990d3a05cc5a6849f07e5028634c869d02e619e40508b0f169a127c1228b4b0b56275c3088aa5052e230452f80aa848b0cb40ca422b807e3cb2050c0a124ed089e05192408143082c1fd8195007e1ba434c84bd06261a740b986750f2e176c1298545131a23d4050420b8d32061c01f820b152a2aa454f8a870ac213741fd840115621ba477f8aba84171a2c34c869d02e606540c391a304161a6401f8675044e2cbc5a08b0f0ac20dd45a681d983b24b52113c013041606541898699030e1a740b9803f0d1615841138b1f045618b41ba8b7e845706d433542278d3206541058313030e00fc11386990d3a05cc11586270f2e2c9469a8b86845719d48d642278d32061c01f87948417065434c869d02e62d4c93985a70b562da45b9869916a6005401f920f0dd106d62d385ab16f9065634c800d020e28dc0ca92a114a9065634c81b5001a054c51b84bd14121a740b9803f1342082c50d8195078e16ac26e8aa50c1e28a20caca37102e041c31283f71422457c37485ef04ca09ac1fd8a290efa333424f84411486161c2af81948417003434c8a37097a1a740b9803f0cf21e5400689a1078e16ac308829714be4aea0dac699001a28dc01f8675036a086452a41b5801a1a6401f884c81c31a8c7e4409f8a8a257a047d18912f900fe34c80e1025a1a640478b3701c200fc07d800d02761a7494a8172807f1a64070869d02e614440da811b007e457c10580211d2e004a01fc699001a04ec070869d02e606d41b28511060609ac184803f014600840e4809f0b560bfc00a409f836a1a64006808f01c209ac1b2851106060c240518b370a26027c4eb420b86ca1a7433a86770bb20a4418282950d6e1ae413e830706a225641058cea836b1a640708065001a04ec7f682530d321a740708173001a023c0da80210cea046c74b80131b4211042d58611052e04ec28886770bb6176420b840f0d6e1ae42a3854d0d8615dc0608fff0f1622cc0e491b902c906d68af8253036a1a64006813b01c23fb440741b581c2023c34c86250dd20fec29885ef005e003459b813b002a2bd44f491dd1f723b744be80e9052e23d470640e18d32003409d820510120384750408f83ee1a64006813b036a203c189868b011e03ec3168021098a432419784d7034f096c4eb418f804e069a047c69d0d3239e429885110cea189c96a9103044e09942f786390c5a386415b8d79241a063c95784d1011d06d634c8531001a04ec2888675002a2aa40da8b690c4e4b5411385ef0c7238646bc9189255e25f2113c69d0c6e19d44249102836b005434c84bd15521a740b9800d233604ea08dc5f50235028e3fa83af1956089c9218d5b007e19e452f836501261ca40648dc1052100fe31d8365007d0266507894e8113))))) (q (q (q (ReplayFast.packedGroup 6 0x313c2f082d3014a40ec0078fed0249033601a86b30d6a1ac45d5843b02be0c84066815917fd033664a80cd050e313a066c00118d6036496086dd0a12329c38380f309321b1464240b78cde19b48224035806a1a143448c6f016e08fc78140c98dce394205bc00105250296169884b0e8d00d600082930d0a1a2411f916b05da08fc05280010d661a1435a86830d0e1ac434480b704da22442ee803518b62e6c5de8c53037a0b0406a819f018f00943ef40b7850617840008c5b173631c4639803d1189029600086b30d0a1ad43588689052617dc11f8c7b11da10c463b84db0bba06f2004c03d007630c2000c0090002007c63d4009800201fc358866f0102188435a86731c8a007c03d86830512313c5d58c5917920f442118008800f3a8407d40018002124c34380250002123c0008495016e14440008007018e1acc3388547014a10e41fd86450c6e1a0c0b98687030e004c06680f7019236a2066cca70193137447640b78002031c24980a50879001e06380b7019212ac2938971018233a2000c0010a4e330446c81d9130500060ec82f10cda1a0c00089d30432075c0d2800713060e6c06680ed045208ac1df8af484570e6c341855f05e21a1460f917104560efc57e422b87361a0c2fe81730c761a24341868705e20efc0558a1b110a26fc5818f2d1f921fac2b48567053e10141ff811705360a8a114c68305e20efc58242198d0e00940ec800705e21a0c34486850736086414586c518760efc02f8a1b15fa47f44df42198d8a31e2047c25b26b9001e00089d303b219b44c180e5019a1b1c2bd852d014a0b8c0d286850d061a2433986b5000e023c0ac81511ffe215467d83850c7603445d88d030f0a2f342c281e2811f000434181d913a61a2433681a5014a1b1c2bd852d13060334003828901ca0b8c34382f1011e044467d87bf01360bcc1df916f1fee1b7c375811112860e8c1d0828d045244a45f38bf904322eba114cc1118922edc10cc49b2081023e00081d913a619b40d286c70af614b44c180cd000e0a240478bcb17a22e2c0a4d12917b1023e00081d913a61a1433681a5014a1b1c2bd852d13060334003868702be215421e843f084e1c9a003c6870d0a1a0c6368c1518f62e6c0478bf102c644a408880070cca0a143dd8c2d18e2172c02f85050691023e35986b50d623ffc6dd8c05120e06f2000c0b3018a0764359867100020a241458149110e388c0fa81ed0a92023c00981418d0e00943448683076e0e6c35986b50ac2041c00a8aa901d24a6434b91af12fa34c40888347211d03de34286830281023e0fa81ed07361a143418c2317fa2ea46538c4d1876302c06b8ff9007608cc07b86df0dca3fbc13b86db0eee0d2c1a984c3011e075e343802482931a1434381d70cda19cc35a86830d0e069436381f325a607bc2bc8187029208645c98be9181e2674613421984322e345c786351729086601d806d0dba3dec10c8bff17d60b6c119914906e240ec1058bf70bc2173438b8bf4843300ec03686dd1ef609ec6088c4f1806035c7f7820b0b960d22105c6850d062b641ce8afc82931a143418b9d190a305c5f98c07188630bc06b8ff9007608cc36f86e51fde1b6c3bb834b06a6023e2c6826115fa419430440018cda06940e681d90cda19cc35a86830d0e023c10580250d8e07cc96981ef1736305463a8c6d17e2301406b8ff9225203dc36e80010e0e0a143dd8149185a31c401d847905560e941d08abe841731ec5cd8c1518da035c8b281f31392058c5f88511086210cc088912918e231bc000850507b60a1461684df0e31023e05980c51c4607d42d9808f08622fc463c850918e1023e0fa81ed0d061a1c3448b9b182a2fc463c8c0518ea035c7fc85830dba1b8c08380150e0e0f9c798819f231a023a0ecc1d906ca031c183820b0926029421c86630d0a1a2478183048417031c6ad41d986ca0c1c33686b51a0106262d092a7117104be18a833125923ee4088816f04a6335c0b9910f13461adc90541058b560bfa069c0d3058a0bea071c0e3004a43bc5a540e3801a0f1c01290ef01c22dca012c40b01c604142b18025001a18b409781bb1d0504be34f8189025e0a9485c817e831306ec4038a2e820b1a3c071869f004a18942db843504a6175c1fd86a719e6046c082805682130c9468a40e3881600340ec820b04321894071802f0bdd038e04f840b045600340ec820b03120e4479582190d0a16dc135864311a6375c48783b723621a04084864103861a3c11480e312420592114c21b038106260ec840b00fa08ac0c4818d013e08646eb86e90d0a0fb41c08a3483af08140eb41d9804a08140fb840b086a076431d8e0704521a9a115c025040a08ac0ebc68f03ad08ae21a8e2d04a60094006853b1f722642114c69f1eca05fc300851916cd07660128205086d02860838ed901d1010e2c380a1085500963478229231e0764205862526e216dc342800d00861564030809f0d4e1a942888299004a32a453491271f8d08a6021840b028608668c781d988161a3c352869f03ee18ec0bf41438d0a189496d40438286102c0218905001a3a4434f81530b6e18940d78253004a180431d83fb1336288c0828948808706ec20581af04a600340428999142e251c51087e305f218b40214143828614540ec4143837606bc12981431fda) (ReplayFast.packedGroup 6 0xd433686c710161a143418687004a0074028863b05da1224137801100021acc33786730d6a1a243388295016e039c00580cb176612846bb81ed0026061c293815f13fa03440a0853517c6068461140b78d0e00943418067136a1a0c34380250d122684189866d0d8e0e6c34b835480cf000410b8bbb176a0afc5dc405185da1224004801100021a1434186870c92182c01287290506006c5289013042e2eec0538bb4806b164c243801d0d8a00d400480010d6a007c00e82ed10e60f4c2c984870abe14440088497052a057c06686890d061a1c34286730d6a009431d8efd070603442c38b7301d2041c4f483ad16d100d6176800900220004342866f0ce61ad434186870d62192414a80250e5205cc1c1862114a200d446b8217177d0076008806e8013002402886c508623254653850917fe056463d4009891232945d5805100220074004800118d630f421d8c9501b200ec81286dd0dbe1d647bd86eb242e327c64d8c4f241a019c05b4009803a2eac0288011000210b46358c3d0012036481286dd0dbe3dec3758c9f189e019c62c8fe50c16207a033c2eb187a0004635824700ce03ac0738c2517923fac82681a31819019e03f824b1c46019665384ff17fd00765d580510022000435986b50d621784032842d191a31ac00480d9204a1b7c37187230e4233b482e8c9b003a0f64033832109b6101c23490131791019e0178c9b0d661a1c3448671137a067c4018bc90f3a06dc6128c0d0a9a1c340e78ca7228a07d4700406580221784028843b00020a3c33187ce80a32eac03280510022000414a8161000231ac642803b0a221acc35a86830d0e1ac434483d3184a074c1de815f00ce0c840cf86a90f7d01960088c3c80a3004461e8bab019e325401d8065019e1784000866f0cda034c6358c850bf6036416a805105da409405d80eb0dba329c3ac8461242e326a069c0cf087502ee0f080ba819f01940088001085a3aec14740b7816e316205dc481051902de3058fe48153000406c84fb18c1019633680650d8d029e5c48fe51771020600080d9019e2eea037c001051d0196337866d0d62019403f8081017618846d84065890e01940758597097101960008c6b1756004461e80d900ca002461290250dca1d0c147800118d632141de82d50ce61ad478980d318b22f24172873f01ce08241c2404984b6286a004c009173e01245c94065885a004461e8c85192a014443985971ba501465d5803b000231ac16a86b30d0a1ad434386b1184a074c028847d19361e6c1f58bc90e4e02a419040519756000463580d9051900d61b280dc80230044013c6850d0e1a243e240118d0e009401a80a700ca004401386850cde19b4341868900de10c40ac81610bf6008c4768173023a011c028916e80df00d41b280650736004408880270d661a1433986b50d061a1c35880b702fe02ac54a839d159211c403780e3070902de013843b090a00d403280110222007c12986850d061a2405b80d502e6011c076cfed0045038e6689234808f1a14341804681bb1a143418caf0bfa082c55840d587360336359866d0d6a191c36385b50436039c10481c4816f02dc12986830d0e1a2404d8fed129d02de1b2839b003e1acc35a86830d0e1ac4344819f023a1efc04d935d0c320e74508806f0c76191c6a6834301c5029e143803480cb00d41438011004e00d403280a702aa05640008fff016e317463e8c81182e301c06c81a10e0502de34286890f4a223a053c15502b2007c35986b50d061a1c5c88b9d174e07c47ff82ef24f62e3c09481a100ad0196008802700ca044400f8c4517d6310c05388ed09b6312c2188c470a121b1462640a78cde19b4066406580220444013801f0cde19b40538bf3019a00045f782d3171a00e45f9868300ca10c45fb85e506e205cc052823b2151029e0088027003e00d400086850d061a2405b8c5d173a31f472886dd1ef6035401188ed09b632042188161014e030c353817281ab0444337866d0bc217ec7c3843118aa32040b282e909fe03ac0d98c82816f00440888027003e19bc33680b7019b17ec2188dac816f004401380350d0a1a0c3438689004623b4032843102c2029c0128172814f17942f18ba1190e306c26c870908410196088801f0876059424280eb02190146000805117de304c4ce8c3e80a3036472886e30e4203745f391291821004601380110d061a14344917f0045004601a8001016e12142188287002205440ad80511732319c5f78c13187e035c8948c5d0d8a13fc6344051806a02dc2428431050e00440ad815100a22e9c5c680650d8a13fc5d4406597222e545c680010d6a1a0c3438b9d07a61f2c1a680ab0a2a29e2028c035016e121421882870022178472886dd0dc63dec39080d902b6054402886850d061a1c34487a504da029c118819f1842312c5f58c110e9615f409d8007040a432403240118bc2000435986850d6a1a0c343868917162f545ed8bd1197a00f416986dd0dbe3dec37587231f0e40ec5e9823100220ba48b58215112216d45ef873908d2200c87f8407037645a494e4027806a1acc35a86b1019a10c45d58ca5004e0c840008c6b02a22ffc1438c4f01b244a464284ff0d8a329a013c0cd1756000463580d9191a00f42188ca5006a094c342868909b6409436e86df1ef63dac01382871cfa)) (q (ReplayFast.packedGroup 6 0x1a24055803917c2327428985150f7e062c57a403980760d9400080470022002c3268ead0d0a1a0c34481d715fa1d9c50d40378002002c14781d70012012401b8253007101767e48b4080731a1c34286830d120cd403740378012012402380270022002c3438037004a094c01c86830d0a01c402e8fed156101c634386850d061a24037ca37020e144c0f5405d9f661d9c3268c491fda0292024c6b32071011e00480470091014613983c080931a0c3428abd011e2aba023c00100163ab434186891fda054a01dc00100160a4a013c027008e00ea013c027001210fa023c161173500ee01d8009174a002c5ca805d00220b4c5c882a71752009c0008293087e0d940ac8b8d0d8a2e743e5834d14ed00ee0088009174a19345d54027804e00de005806e8023004400480011732002c61f800118ca4d9462d815f02a2056c6338bef182644a40e883bf0e6900460008bd5001231945cc800b187e4d947fb86e30ea61b7434186870d12075c00882f3013600dc4b98c5b06ca1efc01d849d1e8a0e8c038403b80021a1c00a851b007500de00480011732002c61f80370d0e1a24341809b00024d947fb86e30e421acc62d83650f7e0efc89483a317de0f140ac8155040e168c08e81068077149c63340378d061a24343800900022e640058c3f26ca144c6338c5b02b20d945f787bf22520efa008c1d7001200046328b99001630fc9b2818b074e1a0c0cf8ff70dc61c840088af515520efc1d18207078900460008c5b033e00e47fb86df1ed600445f7912901e6048c2898c6702c2304c1df92f2802300040ac815518ce1614609400b80220024000800b18ca014401b82bf0e52315a01bc0090022002c0488ca080170004004800b26ca004401b808100761ca434286830d12019c046802303ae05cc0248fed008d01260eb86890d0a1a0c0118059000220cc12d8fad16fe193462881d70d061a14344802304b62dfc176817300f61acc336804706ca04e40248b6920ca12741d1884e811b00046358c3d057e316201dc037000200240059365002202341dd8729012231ac61e8c5900760b449b08fdb0e81023600887290002004401b8091001630f400493651fea1b747da808c81231a1434181d714a10236000866d18d630f462c900102d2182c1b682ed1a5e0ee2040c03700020a52024c6850d061a240248afc806f08fc00882e68017002c1438b9a80172eac0eb86830d0a00045cc8009174a19345bf8689001500462fb8001001202349b2827f006e00442f086850d12328464a843908f23c0c3888c3d00761d1c36e86df0eb21b6c90b8c9b0f36020462c806b1fca3d9c130408d80222eaa01bc011000231aa008c037000200441438c5a806f00dc00080111732002463285e1185620cc3728777014d00de00080111732002463280db0bc21a0c34385f718c210e421e84790a2200dc1438711185620cc01d86dd0dbe332c3ac86eb0db6318c3c1879b07c62eec040806704c2097c048808d0c06461c14040818c3e3bf201bc00118b600462f080090022020432685f718ea0024647843900024d94342828700a200ec7fa8ccb0dbe325c375848f07d61e6c5e2904d033e13a401b922e8103178400880090102029e3038605011f06ec0c5820481031d3c0644051986e0a1c63a40118d0e00940048ba50c9a1a14341868916fe2e6c143800b922a2e4a004c01100020a3c004800b1d76014201ac5fd02f9007626d8fca8013002c008801d05da00245d38081006a3262040c00118ce30e4342868707d61e6c90680b70e4e2f1c01bc1af019d00d60058009174e00046338011187200ec2168c91003a23142f0805080130024216801d05da007c0008035011e198c01b80a701ae304c43980a918d100de35a8011006e0024216800b266e067c0738663011e00d400e82ed003e020401d874701761b8c39080cb019a324c2638d91183600040aa8294819b121c10485bb0971032e0cf80e70372306c2f68d9118fe092c649408181b2067c0738059085a0bb400f8c3308fa02ec01c8bcf0372303c72882390dc630bc390824b1b2230ea01bc663011e00d4008842d003a0bb404080a7019630cc5da80370175032e34286871236198c17686830d1200ec3a386df0dd602ec5e082c5209a067c3c981af0fbe2f7205dc2751189029e008801d05da00046308c2b007609d4665408f806a0044004842d003a0bb4005801f0002023c07393370f36067c61a8c6300761d1c3718721091212e4065857d044607348a28c1c811f1a14343891b006a0044216801d05da0004341868901761e4c0d780cd241a029c6158bbb17aa28ac039808f0fbd029e3058943002203445da861f014d034600881af0016000434186870d1228ac0398295019e1ea45e781550fbe0bcc08e8c0f0a260be410640cf8c161a0c34386891fca0b143ef861f17a5033600086830d0e1a2461a8c6317862f7c16287de81770204000819f016e30d46318bc31fea3f7482640b78d661a1435a868707d61e4439380ba806b004400e82ed0d661a1435a8687016e2e8c1f5879b0f221c9c01a80bb9a2229d40e540b7a56a198c2168ba100222e4c0008b99003a2e2401a819f209a1bb47cd8275242d00d65c9800117322e2416286850d0e246c34186890f2606bc3ef8b8a80170074028800b0c763bf2005c009003e) (q (ReplayFast.packedGroup 6 0xeec036408f95fa27b483292bf16fe18b45be408d80da244c1dd806501030e541b2913d0ec20ecc0e1406d93da2bf4558800d14aa02fc7dc406595fa0e544898065044a0164314885d010201b456c40819a5243d2036cafd072a019402c862910ba01840068a5516fa27b41b6835f061a24f4481406596d201943e0862880cb0194036407d96fe2c7c1b6819f1a1201f422087a71b06157c288837480fb003452a877d07f646e43ad4071800e06a202accdb0d8d001e1c889ed00e22bf40038013134a155402a8b7f05f215540c68391225a0efc0fc839b009604f2003c9ed00e22bf4003839b20ca01ee3168b7e800f00340388afd163e29541c8862d16fe44b400381f900b2156403d855f1e9205bc3e981c480f71b1c33c8146800f2bf48328b69093e34d44558511000e19dc4804071875e003452a80710cf2069c0a382a880e30ebc4898c01012501be4558fbe80db09a42b0801280cf0184009400180020ab2032c0010835016600092aa80ab000476a40518002216a024c00125b5011e0008f58807b00042c7403b80021af201cc0010d0100de083894f21b62842013c69712bd004602f8abd1f662ac2007c88f08a5002e00091090b3d00260d782530d3e003400485e103ee03b48654009881618ec0dd800d149e479c0d7400583620012000c0370012003c337866d004e17ec005855f00021acc34286730d6a1a0c34386b10d1219c400884b111d600e41c280250c5a00ec17b86390a9a355404b83d3018600f411b8eff14522c7c2628a86807b00e43368683001e19bc01385fb0d0e00940b98c7f18861794642403b8016002400884b111d612d43168339245900e6362800a806f0024000936d001607bc004807d096a279a013c6870012004425886850d06009431982e70e52006c11f901300ce275c4e589ed025a4702007c001001e2e6400580090c961ac432e80370d8a2e345ce87bb172a0a4c25787411e962e440f48cd102b6009c5cb400f8016002432580010d6200e4008842d0d8a003c63e8c5f17ea323406c801f22523fdc62286e505da1d0c6aa8f4b1831003e01c800100762fbc00586c518ba00f403686dd0e0e3dec3dd8c3f0932003c157403b807a002c36280d9204a1b9401c801108621eec3a18009096a002c325803b189e310c00f8f4b008e304201dc0d900762ffc8948c84807700243bb82110075011e0f489e68077000434286870d12063c1474039801200049b68037801607cc00486b30ce212d425882dc804f06fc5c5400b806e009c02c80110012192c00084b5001610c4219803b18d2322c6498ca7007a0f6c65e86df0dca1d0c3bb821100722ff40af816117c6308c07984211e96090464186970a0a08c418e82ef050608f46264039800231a401c8c831e96055c611403b8862192c0ac815f02c200ec06c80471ca2007c37186e50e861ddc108804917ee2f7460d8f4b18fe0bbc6bc81ed03363022024ce511f5a036402c84810c5e14245f58be703aa28943948bec808f011c64a403b800231842848bee801719b4363800b0fa2002c0048011096a00ec64a8ca70072011e2848bfe8077002c0088009095a12d400f80ad021a0bbc6bc81ed00762fec6518509192100ee005843b0012004435986850d0e246c25884970d6a1a0c344811b02ca1e4c92f81c68017009c0088009085a002c8b2803b17ea322c27f8c88807700ec0328ca480770004177801f1af207340f6803b18d22fbc27f8c6680771acc33885491e0a00f465e86e50eee084401d8ca3193211fc15887bb189500ee34384b10d661a143418689000e04ec08d84010b9208140618a9505ee44da005c0090002004421684b5006e009c3258039001631a46458c83197a1b943a18f4b02aa308a01cd0950159002e004864b0022009c01b84b50962002c01c8155182d00e6004864b0022009c01b84b50962002c01c803700760554612403b804e0024000803700760554609403b807a078406c82d5197a0a34372847f0eee08440aa8ced183900e621681551831002e216800101ae002c6468c5f003e02b47fb8c7d237a1b92005c0010016319c652801f197a02b437291bd1901002e00086b30d6a1a1c35886890b0203fc3868015020e1b8c08e8721001605445ea83bd06422f6400f80ac806f009c00880090c96000401b8c5b18f200e460a84b50076011c2168c6f18f603fc00f86e5015a1d0c7a58c6c808f31dc63c84fb18e100ee25a800118b60164325843118f631c400f8481015a015463640398012004401b803903ca03ac35986b5096208bc0a78e5d13cd00e600086b5079e339407584ad104900de63c8bf1002213fc2848c77086231c2013cba9004e2e3401b84ff174d00de5d48027171a004421885091741009e5cd8ba900221acc343815902aa05445d38b910b3a2e2c2c0801509f6136c5d0842d173d0046004800126d9002e0ea894080130004004800b0022009c02c9365008e00ec7fb86dd006e07e40b0815500720bd4037807100922fe40288bfc809300049b284ff00923132038cc9d17f6328c23d81df03f901be004800b004e00ec01b815b02aa0044023803905f2075c03787890d0e1a0c3448071092a191c10d87de80e3002401d803702c20302037c00126ca2f445e586c50291012689483c0807300ec01b816102b60d9400486830d0e) (ReplayFast.packedGroup 6 0x6ec89b8fb925f6425c138825d04060d5c77282fd01f21d020e6c00d037107260e3863302e616ac305800d0392060c30841c981fa18cc0b985ab001a0c540e68695039e072403a41cf8c66335c0b941cd9992024a0e4c0d1036e135c33541c7801a18cc0b980db015a02dc18981bd000e03f403a8b6b015106fe18a8313015906f68fe80ac837702dc18a809301be0d520dcc0d901b6021488e80dc836f02148648092836b466c0b941b39eee00820d7c0ff04b604320d3c3b713cd002600493508093002402440078012001a01bc009006d009e00480268023002400841a3801206d2044c0090111066e00482b48133002404c412f801204ba039c00900e5026e004809a832b00240f1405f8012017a06fc00901bd03d600480f4831f0024429418780120bca0b9c00902e5060e00492c48303002448a417f8012197a0bec009230905a6004929c82cf00240e441658012226a0adc009030d056600484b682af00243df41558012228a0a8c009102d053e0048846829b0024420414b80121eba0a4c0090f69051e00488f88283002447f413d8012232a09cc009126904b6004888a8253002455f412780122bd2092c0091609048e0048b0e822b0024543410d8012272a07fc009145103ee0048ae681ef002459340f380122c62076c009113d03ae004896881cf00244be40e38012263a070c009127d03760048a1a81b7002450840d98012282206bc009146d03560048a7881a7002454a40d18012275a067c00913e9033600489e8819700244df40c980121f9a060c00916e902fe0048aa88177002456040b7801226e2057c00915c102b60048a6c8153002456440a78012219a052c00910c1024e00489b48123002455e408f8012258a046c00912c1021600489a080fb00244a740618012257a020c00912e500960048b4c804300240108adf004a025c5814021801200844c6807d16e6010486d801280830184004800d078e008403e804116e50186841806080fb0024012832316050186004800d078e1b640034025801200341e38021131a2aec0129189169501060708b4a804b002455d804116e6002400683c713e60154004802513e50156004831323fe001a020c00900c2004c2608021131a00341e389291d222e1c592807d13e500960048021131a080400683c7015e393c35180fd170d00860128055010a010407e8633004201d2020c009001a0f1c0208adf062a001c8ff89f2804b00240428b03008208dc0124085801201545b98b250f822e1c03dc49f0f920e9a02ec22103cd0156004805516060184020805d013e01ec1ae835f0306059a03dc00900ba2d2c030801300aa2c0c2ac80410166094404a901310321444847811105c1017602088ce80ab00247488b8713e6010456f82f925f62aea020c00900aa2c0c0d489f300820e6c0048e9120ca2e1a020c00913e600341e381a90082004c260805d1576157c18986c7066219dc365819480bb002402a8b03001a0f1c0d485590082004c1c88e91170e2aec1898331022214d47d5912c80ab34940d4404180c206a2012c009170e41944f9400983ee010401281af04a6021402e800900aa255c55789ad13ee29fa027c4c90025009603d8025008207dc042840b001a023434786a70a22375409a863b0cee19ec33f84cb009e06042ff86b904a61884000873f087a27fc147408d907e009203dc07b076e1a3c3538511004a0e44973840b0ab620d409a9247038501ee012839108161a3c35385111202488433f84cb082a05341c1404180820092007c21d06ca058c2df82e10032003a03cc5270ea101de3ad801280e3151c009406985ea143202ec1bb004a36ac1024055837600245394049878e26840838a11258a253c514807302a647cc24f847304a60fec66b8076800f2c7c0248b6900aa023400984c10ac23bfc5be800700f1015602e8afd163e01245b48071130a003452a807b16fa14847a2839b00d2023c02a89ed022202ba02ac4ef1d5212ec33b8055002501ee03d8b1f00922da424f805d00d226140388afd0a4234dc0098ea90222271c8cf407196820124048898500e201e2048c00d01262952024c049130a02440068a551682024e08e90c9156102464f68061002613040248985163e003452a805d15fa244c486807d07922dfa03ed36f01160be48328859225a1f8c16c823503f207fc0fd8259013a019654d927c809336ac032800700921494314406d8abe3f52032c06d15b101761dd800d14aa0244032898500fa2d0408e805d077602440328985001a295403e8b41023a27b404b8ad9022a029203ec3bb012201944c2809700fa2b62048c091130a025c56c807d012226143208913014e024c56c40a7801a29548d78b40814b2c7c04585d500250246489808080fb024403e85c116d1025e1b28226812318b43198d2b06c22b644f6800d14aa05cc558869316fa16ac17f8857208637c430a8b41002612ec0b784410a9a023e2a9855700262da42b08266811b024456c808d15fa1cac0068a5501222b64046808e81230184038408d811a15f408a408d872a1554489808d15b206340d489a502120874093804b006501e60468ad880db2d042be8115013e0db40368afd002602442af8078812308942ac87ff0d8e12240a5882480f308941ca855920de20440b78511038a4c04025807880db)))) (q (q (ReplayFast.packedGroup 6 0xc08681a90c4a001c0008159001a021435b808701a21004321916d022219041c8925f0b69021e066810d035200040ac800d072203e40db81110ac2065a03fc25b1fda04542008964805f419406840038722000c01d4019872238ac37b40038982073c1c880590352000c22080190cfa188414b802f03a20e4402c81a90006110400c867d0c420c9c03f402f8552027c4099230803300bc00c80a3072201640d4802f052e13040e7800d000218740e8804701ca021c19680dc81cb0cb40a9408789fa0cb404240518196049494a80dc808f024c048810f017d00be00184410982073c0b9839100b200340d4800102e2188452f83830712001c2d2839b02de00cc023817b0a6900661c88e450982073c02c81a9000238ac00c830f1e120394017838503820a5c02881d1020617ba017c39100b20aa40d482b30982027c0b78feb250a14d200cc6510722391402c81a9075e021a001c019055213040e7839100b2003404f81a90c160004299855f246214e40b78109070e0e241cd87cf062219f400186410b1200bc0428153020e037402980fe805f05cc01780070b4e00cc0bdd19b02f60352017c3eb2411006615484c1013e14cc2af9231003200bc0e9807f80fe17ba0e9c391052e13040e781d080330aa426085330abe027c8cc801882f7001c0b981211f6603c402f870901090486048815303023fb2078c0351bfa160c77340338182033494a810680330e4402c82a9098214e40b783850a66157c0ed809f246206a4159807f052e073c0cf836d0c3a01440e88019006603c40bd8f7f024215842b58147019a093440041219dc2049a00cc019024107460b98001001a001c023919b0126017c0488edd01a9073e1c880590c7606a201dc0c30075043e06a8053022903e61c892e70ab6031402780fd0212193c07c810e839b001c2d484c1039a112429990110ac202fa0e6d011022907268878172838f05cc0c6c5ab1d2e215c08a4163818a030c009416182de0632008c00700f200340088023006a06040b04011801a05cc008808500f2001c0e387b70b82058a008c079219200420e3c10d222e03fa0ddc4490041069e049808b0229069603c8fca8333066405b41a384a600348b683fb1346001c20081ae8333022c05d4193a19202420c6d271018901e6088807882c7035c94a802482c346d4048415f9dc20302038c0b900e1056e02780b909dd04ae042800102a604ac832413d892e1b3a095c12b073604f40fc809d8d8e027404f413d800204f40a9414f9e5a035a09ed12d010904ae042807d020e0804000912d02a5048629684d2821714b422f40138a96004a07ec54d002503e622c801281df15e400940df8aee004a062c18d0025030e2aa80128173154c00940758aa2004a035c20111b5011e07f81730002054c0038023233a17e40b487f9020d00fe55280e0807306540048106805b00d432a81068057432408a402981c20804065401b81fe173c08640018002037a005c00d021a02ec86280fe8003002c0008e910a4200fa005c00b0c6618dc42a40019d22002c31681a9005618dc32e801b00021bfc0d24001801600ac32e830b0c66000433f8047064e0c94748862d035200340148f4f052200b40b18e8113ce04f40a7402d801a177407e91528053002c316800d005619741858001064a1ef433e83110cfe18cc89590ef02e6068c0a789e70052071c2bc80c30d7604ac0ad402ba1de002c3168001064a1ef435c81c70c4e18cc33f80470c723a440d4800d029e19644f38633001a048414788bb1e0603bc0b0843e8037002c32e86390c5a0ebc3349231061a32ac1674001801618b400d87bd0c660b9c74881a9001a00b401586b70d7239148f78a13070603e431b89d30d8a064c2a38cb3000235cc21c402b805a002c316801b0f7a18cc00686370cba01ac00b802b029e083c3558039000210e4272841880d70c2c4e98029076e0aea016c00b0c5a006c3de86391d2206a43138ec3061604f401481a7059e0e2a00dc01b0c4e2b8a00dc00b0c660004018801b0872331420c4029834e1b1a005c00b0c6618b401682e7064a195c01483b70b360dfa014c63305ce00a432d933913cd00b6748800b0c5a18cc394800d0cf200fc34c80fd029e00b435c81c707060ed46bc402d801618b434c8021001a18cc39486791d2200fc07e80070cee06a431c8283227e006c01682d700ea1aec32d8d870a4204440dd81b7052a0fec0359207049101d60e3838926320662005d0ef0216196c32b8e910c5a06a411683b70166031405c800d03921aec0af81e904121afc0f9911f001603f403a81b11fad002e319810b0cb60edc0e486bb0c5a22fc0af86bf018602cc05c80c5041205cc01085ab051e37041c5867f0622002c0adc15b0cd5057e31981730c5a00842d58e910d8e00fc07e80071d5a0a4c944815e839318b40628db9038d057e01f867709e6057c0dd41c7876e031448581ef112506ee33b84ed007d042e31c81bb1af103e60cc873b021603e20ddc62d1d2200340d4813d21de053e00380c902a247f40a7413d801a43bc07e8151029e04f48c4814880eb18cc877807481f33ce401c4047808e0b9a06fd0ef01be18b401040df9cf6071c0e48007039a0c5406f91ff0125037e0e381cd0392001c31981730b563a44325805501be032c0668695062a) (q (ReplayFast.packedGroup 6 0xf1412a81a103fe2a6c29c402d801a016c189819f000200c41988187018e055c0168aa5225a125c0fc90388063067c02d804d0aae147c6a783130662044405280c9006202d404640a58222155c8fe887b000d013600080f7021a00ac07d8aa5225a125c8994005813e00342db8625009a0012046c51f0aae393433b8e0880b7025c019c001001a02bc05d80db016e02b401980e900b6023404481bd000d016e02d80a7017602b41b2913d04420ecc018408980d606ec57c405b8176000401980af016e03a40298128806702ec05b800d014e000405780d9011a00cc2ab88af0a3a001c0448fb30fc605cc17c805b025100ce05684c101b2003406d8033015202340cc80db016e029405d917d23ba45ec71c8319062e100c1fe82530112068c0d5915f02e61c4c0108eff213a368206cc0b7000202bc02e8129154a125c0c5405d86ca0172056c0bb016e003406d800100ce02bc074849f037e02b4197825301120cb401080d902e6268c1fd8473058a194a06cd25b057e194a03ac0f900ce003426080dd002e008477f80d90abe36ac03a41218002064a08ec52102b611240af410f822214840ad40f1893e4a3469b80f080c343240304039801a00e2015c0c5005500b6000800d030e00b40c74109859605ea07cc017035103c602780b9234d03964d1817281bf0cac8648e4f02ad0316091811d01d501b6033806d0042031422487fd02ba020c718406d8222087c2ac801700da00943c787fd0fe6057428f81c50fe24ad40c4406d843e1564036816f0316087c08881c10106125c70c92b504f232ec003406d897e01b429a40c5822203dc012821f0ab203140108025022202bc07b8449043e156421592710abe05bc0e081c5019e1ae485982a11c36001c85892b51c322282062c017072200840b081c481870774012409b8136038c0618d1f22be20c401240c3819e043c00340a1a18a001a04dc0a10136001a050c017015e4314067409b802e04c405740958b8e054c04280950046383a04ac36d077618ec0dc802080eb008422481511b4205cc04f805901b6060c7724059800606a405986c70dae0ed441d4017802e1894001404780b20372016c00d002a1aec03a802d00fa03fc06e812b010a13042af82f90a6a4084501816f01b60a5c941402d80ea011c0168006808f0c4c00a8095008e45f4075404780ea3fb412d8046812b01d400a80410156048c0808047812a06ca016cfed04a61adc0238021005a048c2248da1039100b618984bf005902560238007021a005403fc0e123be0342023c015003a011c04780fb024e0494065806ba2be094c57c813723e5011e00e800d008e054c07f810700b3014c0424047865a0074023404b81ce157c02b85868087018405f809b034e467a01ec56100d500762ab8075007a130400e403d8d6e00342db8015013e06c4047815701f6013466c80ca8067023408e80a8803b007435b800d0b6e00542ab809f0362013401980f701c605f466c80ce8067005400685570d6e16dc04f81b100661b1c1cd9065002a03840689189012500ce00a804d00ea155c2db86bb0d6e157c01e8533088205c414b8033021a0384068817f0f724772019c6b709f9007603a800d002a054c06e812b09820214039855f05f20b2409b8532802b010c2ac855b0002027c00e80ab002a0094025802f915600ba00ec0c30ab21adc0018033001a010c000901f004218ec0b9801d02da030412982cb01c900762ac80c30ab600340198043203e008431d817300b2000443e813b1f720074129915f000e467459b4059818615642ad86b7000600cc02180e90152059c43e40519f960074088837308e5012e00a849f0049010e06185590ab6003407f86b7000602ec07d800101ee027c0918fcb023e0c5407980330d7604340519065225a001c455812f0b0a010c66640338abe156c04f86c7073600342ac80c30d6e000c2b08127014205b496b80cc8063356c0e181731d2e0082016c797039100666968137058d005e001800d00b206a435b802d002e0e4401880c50096006401980df043500ce30b81628063050c02c81a90c461adc0168087006204fc02881f9006646a4288833680a304fc35b80170722012c0e58185012a070a018c087000e050c02c81a90c461adc0168391006207e4025816f1fb2041c03f8014806300c4019c127225a0302018d1a91a6e2cdc24f811a805b01640d4863b00020e44001802d00624b9c192814e8063021c0038143001a01640d48003005a03e40b9803300a20e44722814f00620424161816f073604840788f48829f050c006817300b2021c00386b7005a20e4028803302ca3ecc0a781ae82cb431c0a9402d801a001c0b985a7005a06040b285d2805b050c0b98059000e021c01a85cf01ba03fc17c802c829f0be401a86548287000402c8007010e050c12d81a9029e024431d8fb302e5053e003808723fa050e6ae8059000e003409d8169029d02ce0598213030a1c9202cc00d000e0004090839100b2001c6d5814302d246740bdc63b02e5050e043800704b63fb403f80d2821f47f404840a381fe06bc1974059800218a402c4087814613040878021010e032408684491dfe36842af81730e621b5c1da83b71075043e04380a3001a02140a18007098218ec0da8092820700340db40e5a2be001a051c067010f) (ReplayFast.packedGroup 6 0x4e003800d01fe04548fe810c802300142be80130022048c08d8f2c8023005401080030032004c7dc8253062a0cc406280170022001a00bc013024600142be801900060c54198801500423ee408b811f01f603b42e3825707fe06ac38981151302425c0e688d4802b004c00c8003062a00347dc825322be028c0034013800a002424f8017002a000c00280191f72094c0098009093e006c01081310212001a00bc003000a005c00c401ba4da11241fd84011b4203940034013800600640028013002f02ac7dc8253251e144c00b401380060014009801b0082252c069401b8026000c00c83150012006c198906502fd006e00980050012127c00c80030afa006c94691af00ad006e453800880270014004849f0032000c04f80130abe0dd446d81f9003a006c028401d8012001424f8015800a027c0178008802700540028009093e000c00c8315013e0cc4088801d02de004c2208d97010607040fc88ab0781007600180050032027c0378008803705bc0374019805a0012008c01102190026002857d001a000c00080f702a60c5419782530012009459b91c1002f3cb400383fb04f2268c010810502e50026004800d0002054c005c003062a043c1984009800a15f40068001013a054a002c001000a000c00681531f96000400280c1001201b407b4009800a000400680c100ce130400181530272038c0ba8fcb0222061c28f8e4d0aae19dc6b04005800a0084001836d001a0024005810701e6049c066801705f20a84003819b1406094c07380118542496c0978e3302e5002e001836d0042019c0058011021a3f2c00c84c11af6233c07040198222019c22484c102fe3be410f816f0382020c02640118016019c01080030542371495f8efb0c2603b407d844b073e21648968e730eb9002e0068067004203fc224800306da060c3094009800a00440a0801b02e602c4002800b0022000c006801906da067400681070222002405c887a8037001400880210006335c0664019800a004406680f30042000c1508efa8023000c006802100ce0044150801b01fe0064166807c8033000c1b6805c802301e4081400b80060db4006800500420004003801700ce01e4008864502160ae4005844900323f2c042401985420d947434017820e431406640058006005c00c801b019a028400b80190036189400e801f1a3e033407980e701160024002401f872a00ea00ec0170032006c0a08003098204cc04080e6803706940014019801a000408380190c76004200cc07900ce0034001875700fa01cc2ea4017801a005c083800306da003400080dd012a00740034017802e033400d800704b63fb405f40178032005a00ec6250b6e019c8af86e914d2190448b4019802a006400dc13100050066001800d000e18ec0b98035252a006c8ce8fcb05960fec0888f6d01a1005e001836d001a0e6400b8019000e18ec0b98fcb1f7204440d7825b00fe46741fd8cbe8033000400e87c6802f033409380e71f9604040048d1f000d000e014801f0006019c0198019044e03e4000802d002e033c0718047024a0514061809b0222047401040178006019c0198019044e003407c802d003e005c0158020802f00cc00c82270046005a00fc0330032089c00f401980320034019800300ce03e40008365003e00a4016809b005700ac087818f018e0cb402a402b80c206dc19a90c900d6017a014c00300ce003401980f9032a043c01c4019801a000c033802100320d94011810f0329008e00f800300ce000401680230242044408e40238066000c03380f9005a007c01180290126432408880f08047000c016802301aa043c86440238066000c03380f9003e127c727803e803f000c033803301f2000407b810d01e600c4075401986ca005e00680330006019c07c8039005a00ac00b804301a9005e019800300ce03e4006802d000243240c380c702ae127c06f803e8007008c019800d000601f404b8033001a01d407f4003807a008c019800301c203ac00b80210c7605cc94a8007057a05cc94a80070292023c17c906500a6039c8af88af04a601047f68edd066a1d3400c40178982112481a92511b42157c04781731a964192001c033002e00840e3801f0abe00cc00b8021007a40d401980f9000602cc1c88017010e05546ad8f49016a05bc334890b251603ea00fc033002e021c01e805b02e61a743cc801f00b1016e0198017031a008200fc01f1c1e04b201ec02300660004006813901ee054c07184c1002e00840488eff0626157c3cb81730d3a0162011c05b0002008c2be802d00ca02940468089019600f4086408985f203ec06a8fe90112130469b8fd92022001c0d0825b0b921742046c57d011a0562052c001013b03dc04d81bb02bd023624f82f901f5019602d857d033e00040238065093e00c40ac4065833e016c2be8653008f000407a40319c9e03ea016c001001a054c02380fe8047016c006802d010a037407f84c1001a00040a982f9033e04ac501855f052e14cc77f8441004205c431d800702e6008c8ce84651dcd00b602d8001005a045404980d50122053405f84c100610136299846f0abe04f2018c2f90fc60964501823520ca0f149b7839b05b207e40fd81ff00ca0272016c05b001a000401680c101e6049c0668147032a419417c8fed0746130408c81130742))) (q (ReplayFast.packedGroup 4 0x162c0fc8015008200440d08fbf0736018c3294017802e002c00780150082001400480030afa004c18a809f0d8e034c1cd869720aa3f2c0d0834711b5005e005800f002a01040028009000615f4009809f06ea4a342af86c7073605aa00ac0050012000c2be800b001e004c24f8315013e144c25e84dd251e461c1fd800700961b1c374839b0042422407040138246046c0628f50801f0014005857d0022004c091811b097a137c088800e80270044002807b0011002e008800b072a156c10e8135071e004c03b83d71fbe0e9a009c00b002200142ad8135072a087487b400b8016130400285610006004c18a90210a6603ac2248021004e18ec0b98fb70262001a005c00b00270034002800102a603fc03e80130172013c0878073035a365c0b7844101f9004e00680050afa000c1b680368023006400280130012005424f80111a6e3f640fc816f002e04d400d4017800a004c00180150ac240d401090db0262001c00b808e803748840c881c0802f00140048013093e0034001836d002a34dc1018fd902ee05e477084450886436c0a580991f7201a4022825705450056002801300220024001836d0172013c00a844100e203f42af80ef0b89005600880050026002402780b913261df2009c0130022005412980bc802b000c0068fb901fd) (q (ReplayFast.packedGroup 1 0x142be800b00120034007836d000203fc06b851300fa12f426f928f018e001c03580488023000c7e580050afa002c0048003001e004c24f80170abe) (ReplayFast.packedGroup 0 0xc1b5800080070de4000c0110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37630 : (runProg 6 (evenMask 217) (s37630,get4 s37630 0) p37630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h86 h91 h100 h102 h107 h116 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5321 u91 91),Z774,Z774⟩,⟨Z1729,Z6234,Z1729,Z1729⟩,⟨Z2671,Z7326,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4458,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5459 u91 91) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1995 7),Z6586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7637,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4675,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z5645,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2197 43),(R Z6818 u68 68),(R u43 Z2197 43),(R u43 Z2197 43)⟩,Z3412⟩,⟨⟨Z625,Z5043,Z625,Z625⟩,⟨Z1490,Z5863,Z1490,Z1490⟩,⟨Z2461,Z6986,Z2461,Z2461⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4329 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R Z5367 u102 102),Z798,Z798⟩,⟨(R u43 Z1779 43),Z6334,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2770 u125 125),(R Z7413 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4546 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5488 u91 91),Z1032,Z1032⟩,⟨Z2046,(R Z6682 u116 116),Z2046,Z2046⟩,⟨Z3079,Z7699,Z3079,Z3079⟩⟩,⟨⟨(R Z461 u12 12),Z4703,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5744 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6850 u68 68),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3472⟩,⟨⟨Z653,(R Z5206 u86 86),Z653,Z653⟩,⟨Z1558,(R Z6002 u68 68),Z1558,Z1558⟩,⟨(R Z2505 u128 128),(R Z7058 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4361 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z5394,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6410 u28 28),Z1871,Z1871⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7506,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4577,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R Z5540 u102 102),Z1079,Z1079⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6742 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7754 u28 28),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z485,(R Z4937 u91 91),Z485,Z485⟩,⟨Z1338,Z5777,Z1338,Z1338⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,Z3547⟩,⟨⟨Z699,(R (R Z5258 u86 86) u102 102),Z699,Z699⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6074,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z7139,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4210 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),Z5415,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),Z6506,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4649,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5584,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6781 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3353⟩,⟨⟨(R u76 Z591 76),Z4977,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1435 84),Z5835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2402 43),Z6928,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3651⟩,⟨⟨(R u7 Z725 7),(R Z5292 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6150,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z7251 u28 28),Z2613,Z2613⟩,(R Z4243 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4298,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z782,(R Z5325 u91 91),Z782,Z782⟩,⟨(R Z1735 u36 36),Z6266,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7347,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z266,Z4463,Z266,Z266⟩,⟨(R u84 Z1001 84),(R Z5465 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6614,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4683,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5711 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2207 43),(R Z6823 u68 68),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3425⟩,⟨⟨Z631,Z5048,Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5954 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6995 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),(R Z5371 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1797 100),Z6354,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2821 u86 86) u102 102),Z7438,(R (R Z2821 u86 86) u102 102),(R (R Z2821 u86 86) u102 102)⟩⟩,⟨⟨(R u7 Z315 7),Z4562,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R Z5492 u91 91),Z1044,Z1044⟩,⟨(R Z2056 u36 36),(R Z6713 u68 68),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7720,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z469 76),Z4713,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1282 u91 91),Z5761,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u76 Z2287 76),(R Z6866 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3498⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5214 u86 86) u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R Z6018 u68 68),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z7070,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z5399,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6430,Z1879,Z1879⟩,⟨(R u119 Z2874 119),(R Z7525 u28 28),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u71 Z332 71),Z4583,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5549,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6755 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),Z4947,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1353,Z5783,Z1353,Z1353⟩,⟨(R Z2344 u125 125),Z6896,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨Z703,(R (R Z5265 u86 86) u102 102),Z703,Z703⟩,⟨Z1638,(R Z6094 u116 116),Z1638,Z1638⟩,⟨Z2563,(R Z7178 u28 28),Z2563,Z2563⟩,(R Z4215 u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4428 u102 102),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z905 84),(R Z5425 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1931,Z6522,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7593 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4654,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5610,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2177,(R Z6795 u68 68),Z2177,Z2177⟩,Z3372⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5010 u102 102),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u76 Z1439 76),Z5841,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u43 Z2408 43),Z6940,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3689⟩,⟨⟨(R u71 Z740 71),(R Z5296 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6178,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2635 u55 55) u179 179),(R (R Z7255 u28 28) u116 116),(R (R Z2635 u55 55) u179 179),(R (R Z2635 u55 55) u179 179)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z5338,Z787,Z787⟩,⟨Z1746,Z6298,Z1746,Z1746⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R Z7358 u28 28),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨Z270,(R Z4528 u102 102),Z270,Z270⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5469 u91 91),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6638,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z7667,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4687,Z440,Z440⟩,⟨Z1235,(R Z5730 u102 102),Z1235,Z1235⟩,⟨Z2242,(R Z6832 u68 68),Z2242,Z2242⟩,Z3443⟩,⟨⟨Z638,(R (R Z5193 u86 86) u91 91),Z638,Z638⟩,⟨(R u126 Z1536 126),(R Z5970 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2484,Z7003,Z2484,Z2484⟩,(R Z4056 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4346 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5377,Z811,Z811⟩,⟨(R u100 Z1849 100),Z6370,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u119 Z2855 119),Z7455,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4566,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,(R Z5497 u91 91),Z1064,Z1064⟩,⟨(R u100 Z2073 100),(R Z6718 u68 68),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z3204 126),(R Z7736 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4722,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5768,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,Z6884,Z2313,Z2313⟩,Z3505⟩,⟨⟨Z679,(R (R Z5218 u86 86) u91 91),Z679,Z679⟩,⟨(R u127 Z1588 127),Z6038,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2524 57),Z7078,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4391,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,Z5404,Z859,Z859⟩,⟨Z1894,Z6450,Z1894,Z1894⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),Z7546,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z336 7),Z4628,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5569,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6766 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7778,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4955 u91 91) u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1360,Z5820,Z1360,Z1360⟩,⟨(R u126 Z2377 126),Z6901,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3632⟩,⟨⟨(R u7 Z710 7),(R Z5272 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),Z6118,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7217 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4225 u86 86)⟩⟩,⟨⟨⟨Z194,Z4443,Z194,Z194⟩,⟨Z932,(R Z5436 u91 91),Z932,Z932⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2952 121),Z7599,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,Z4659,Z387,Z387⟩,⟨Z1182,Z5615,Z1182,Z1182⟩,⟨Z2186,(R Z6806 u68 68),Z2186,Z2186⟩,Z3378⟩,⟨⟨Z602,Z5018,Z602,Z602⟩,⟨Z1464,Z5847,Z1464,Z1464⟩,⟨Z2431,Z6953,Z2431,Z2431⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R Z5305 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z6194 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7295,Z2655,Z2655⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4316 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,Z5348,Z794,Z794⟩,⟨(R Z1763 u102 102),Z6318,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u119 Z2749 119),Z7384,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4539 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1025,(R Z5483 u91 91),Z1025,Z1025⟩,⟨Z2032,Z6658,Z2032,Z2032⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7676 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z457,Z4699,Z457,Z457⟩,⟨(R u57 Z1245 57),(R Z5736 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,(R (R Z6842 u28 28) u68 68),Z2254,Z2254⟩,Z3449⟩,⟨⟨Z647,(R Z5202 u86 86),Z647,Z647⟩,⟨(R Z1547 u86 86),(R Z5986 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2498,Z7027,Z2498,Z2498⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z5390,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z6386,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7476,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4571,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1073 u86 86),(R Z5503 u91 91),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R Z2080 u102 102),(R Z6722 u68 68),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3208 126),(R Z7749 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4932 u86 86),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1322,Z5772,Z1322,Z1322⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6888,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3522⟩,⟨⟨Z689,(R Z5233 u86 86),Z689,Z689⟩,⟨(R Z1600 u91 91),Z6054,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2541 121),Z7112,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4196 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z5409,Z881,Z881⟩,⟨Z1914,(R Z6486 u116 116),Z1914,Z1914⟩,⟨(R u119 Z2908 119),(R Z7578 u28 28),(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4640,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5575,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z6770 u68 68),Z2145,Z2145⟩,⟨Z3326,(R Z7835 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z582 76),(R Z4961 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5826,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2390 126),Z6921,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5285 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z7239,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4232 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R Z5441 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6558 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7620,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4665,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,Z5639,Z1197,Z1197⟩,⟨(R u43 Z2193 43),(R Z6812 u68 68),(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z3385⟩,⟨⟨Z618,Z5037,Z618,Z618⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5855,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2443 127),(R Z6972 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3756⟩,⟨⟨Z758,(R (R Z5316 u91 91) u102 102),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6214,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z7303,Z2659,Z2659⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,(R Z5322 u91 91),Z778,Z778⟩,⟨Z1730,Z6242,Z1730,Z1730⟩,⟨Z2677,Z7337,Z2677,Z2677⟩⟩,⟨⟨Z247,Z4460,Z247,Z247⟩,⟨(R Z969 u91 91),(R (R Z5460 u91 91) u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2007 71),Z6590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7641 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z5648,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2198 43),(R (R Z6819 u28 28) u68 68),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3413⟩,⟨⟨Z626,Z5044,Z626,Z626⟩,⟨(R Z1495 u125 125),Z5864,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R Z6990 u116 116),Z2463,Z2463⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4330 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R Z5368 u102 102),Z799,Z799⟩,⟨(R u43 Z1782 43),Z6338,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 Z2800 126),Z7417,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4548 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1034,(R Z5489 u91 91),Z1034,Z1034⟩,⟨(R Z2052 u36 36),Z6690,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7706,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z462 u12 12),Z4704,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5745 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2284 76),(R Z6856 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3489⟩,⟨⟨Z654,(R (R Z5209 u86 86) u91 91),Z654,Z654⟩,⟨Z1559,(R Z6006 u68 68),Z1559,Z1559⟩,⟨(R Z2506 u128 128),Z7062,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4362 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),Z5395,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z6414,Z1873,Z1873⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7510 u116 116),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4579,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5544,Z1082,Z1082⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6749 u68 68),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u127 Z3256 127),(R Z7755 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z491,Z4942,Z491,Z491⟩,⟨Z1339,Z5779,Z1339,Z1339⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,Z3550⟩,⟨⟨Z700,(R (R Z5261 u86 86) u102 102),Z700,Z700⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6078,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),Z7158,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4211 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4414,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R Z5421 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,Z6510,Z1923,Z1923⟩,⟨(R u57 Z2941 57),(R Z7590 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4650,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5602 u102 102),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6787 u68 68),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4989,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1436 76),Z5838,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2403,Z6934,Z2403,Z2403⟩,Z3661⟩,⟨⟨(R u71 Z733 71),(R Z5293 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z6158,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2617,(R Z7252 u28 28),Z2617,Z2617⟩,(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4299,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z5333,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1736 u36 36),Z6282,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2719,(R Z7353 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z267,Z4464,Z267,Z267⟩,⟨(R u84 Z1007 84),(R Z5466 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),Z6618,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R (R Z7650 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4684,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5712 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z6826 u68 68),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3427⟩,⟨⟨Z632,Z5049,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5958 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6996 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4342 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),Z5374,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1817 u107 107),Z6358,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2852 119),(R Z7446 u28 28),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z316 7),Z4563,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5494 u91 91),Z1046,Z1046⟩,⟨(R u100 Z2061 100),(R Z6715 u68 68),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7721 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4714,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1288,Z5762,Z1288,Z1288⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6869 u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3500⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5215 u86 86) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1577 u63 63),(R (R Z6022 u68 68) u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2518 57),Z7075,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z5400,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6434,Z1885,Z1885⟩,⟨Z2878,(R (R Z7529 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),Z4584,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5564,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R Z6758 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R (R Z7766 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z520 76),Z4948,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,Z5784,Z1355,Z1355⟩,⟨(R Z2345 u125 125),Z6897,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨Z704,(R (R Z5266 u86 86) u102 102),Z704,Z704⟩,⟨Z1640,Z6102,Z1640,Z1640⟩,⟨Z2564,Z7182,Z2564,Z2564⟩,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4430,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z906 84),(R Z5428 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1937,(R Z6526 u116 116),Z1937,Z1937⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7594 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z369 71),Z4655,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5611,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z6799 u68 68),Z2180,Z2180⟩,Z3373⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5014,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5843,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u43 Z2412 43),Z6941,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R Z5298 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2639 u55 55) u179 179),Z7259,(R (R Z2639 u55 55) u179 179),(R (R Z2639 u55 55) u179 179)⟩,(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z788,(R Z5341 u102 102),Z788,Z788⟩,⟨(R u100 Z1752 100),Z6306,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R Z7360 u28 28) u116 116),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨Z271,(R Z4531 u102 102),Z271,Z271⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5470 u91 91),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6642,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7673,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z446,Z4688,Z446,Z446⟩,⟨(R u57 Z1239 57),(R Z5732 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2243 43),(R Z6833 u68 68),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3445⟩,⟨⟨Z641,(R Z5195 u86 86),Z641,Z641⟩,⟨(R u126 Z1539 126),(R Z5974 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2485,Z7016,Z2485,Z2485⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4348 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5378,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1855 100),Z6374,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7468,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4567,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R Z5499 u91 91),Z1067,Z1067⟩,⟨(R u100 Z2074 100),(R Z6719 u68 68),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3205 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4723,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5769,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6885,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨Z680,(R (R Z5219 u86 86) u91 91),Z680,Z680⟩,⟨(R u127 Z1589 127),Z6042,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2525 57),Z7089,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4392,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z5405,Z864,Z864⟩,⟨Z1897,(R Z6454 u28 28),Z1897,Z1897⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z7554,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z337 7),Z4631,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5570,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),(R Z6767 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3322,Z7782,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z576 76),(R Z4956 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1361,Z5821,Z1361,Z1361⟩,⟨(R u126 Z2380 126),Z6911,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3633⟩,⟨⟨(R u7 Z713 7),(R Z5273 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),Z6122,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7221,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4446,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5437 u91 91),Z935,Z935⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),Z7614,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4660,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,Z5630,Z1184,Z1184⟩,⟨Z2187,(R Z6807 u68 68),Z2187,Z2187⟩,Z3380⟩,⟨⟨Z603,Z5019,Z603,Z603⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5848,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2435 127),(R Z6957 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3750⟩,⟨⟨(R u71 Z749 71),(R Z5308 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6198,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2656 119),(R Z7297 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,(R Z4272 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4318 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5350,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1765,Z6322,Z1765,Z1765⟩,⟨(R u119 Z2757 119),Z7385,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4540 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1027,(R Z5484 u91 91),Z1027,Z1027⟩,⟨Z2033,(R Z6666 u116 116),Z2033,Z2033⟩,⟨(R u121 Z3046 121),(R Z7691 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z458,Z4700,Z458,Z458⟩,⟨(R u57 Z1248 57),(R Z5738 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z6844 u28 28) u68 68),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3469⟩,⟨⟨Z650,(R Z5203 u86 86),Z650,Z650⟩,⟨Z1553,(R (R Z5990 u28 28) u68 68),Z1553,Z1553⟩,⟨(R Z2501 u128 128),Z7038,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4358 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z5391,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6390,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7491 u28 28),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4572,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1074 u86 86),(R Z5504 u91 91),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z6724 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3209 126),(R Z7750 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4933 u86 86),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1328,Z5774,Z1328,Z1328⟩,⟨(R (R Z2321 u61 61) u173 173),Z6889,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3524⟩,⟨⟨Z691,(R Z5241 u86 86),Z691,Z691⟩,⟨Z1606,Z6058,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z7122,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4200 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4404,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z5410,Z882,Z882⟩,⟨(R Z1919 u102 102),(R Z6494 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u119 Z2914 119),Z7579,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5578,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6772 u68 68),Z2151,Z2151⟩,⟨Z3327,(R Z7838 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z584 76),(R Z4962 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 Z1431 84),Z5829,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2393 126),(R Z6922 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5286 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z7242,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4236 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4452,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R (R Z5454 u91 91) u102 102),Z943,Z943⟩,⟨(R u7 Z1986 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7621 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4666,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u20 20),Z5640,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2194 43),(R Z6813 u68 68),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3386⟩,⟨⟨Z620,Z5038,Z620,Z620⟩,⟨Z1484,Z5857,Z1484,Z1484⟩,⟨(R Z2449 u107 107),Z6976,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3794⟩,⟨⟨Z761,(R Z5317 u91 91),Z761,Z761⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R Z7310 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R Z5323 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1732,(R Z6254 u28 28),Z1732,Z1732⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7343 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z263,Z4461,Z263,Z263⟩,⟨(R u84 Z997 84),(R (R Z5461 u91 91) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2010 71),(R Z6594 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4679,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,Z5650,Z1217,Z1217⟩,⟨(R u43 Z2204 43),(R Z6820 u68 68),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3415⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨(R Z1496 u125 125),Z5866,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2472,(R Z6992 u28 28),Z2472,Z2472⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4331 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,(R Z5369 u102 102),Z800,Z800⟩,⟨(R Z1788 u36 36),(R Z6342 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2803 126),Z7418,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4560,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,(R Z5490 u91 91),Z1038,Z1038⟩,⟨(R Z2053 u36 36),(R Z6694 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7712,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z464 u12 12),Z4711,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5748 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2285 100),(R Z6857 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3491⟩,⟨⟨Z657,(R (R (R Z5211 u86 86) u91 91) u102 102),Z657,Z657⟩,⟨Z1564,(R Z6010 u68 68),Z1564,Z1564⟩,⟨Z2507,Z7063,Z2507,Z2507⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4363 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z5397,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z6418,Z1876,Z1876⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7516,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4580,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z5545,Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z6751 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7756 u28 28),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z493,Z4945,Z493,Z493⟩,⟨Z1340,Z5780,Z1340,Z1340⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,Z3606⟩,⟨⟨Z701,(R (R Z5262 u86 86) u102 102),Z701,Z701⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6082,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2556,Z7160,Z2556,Z2556⟩,(R (R Z4212 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),(R Z5423 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1925,Z6514,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4651,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5604 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R Z6793 u68 68),Z2164,Z2164⟩,Z3357⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5007 u102 102),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5839,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2405,Z6935,Z2405,Z2405⟩,Z3665⟩,⟨⟨(R u71 Z736 71),(R Z5294 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),(R Z6162 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,(R Z7253 u28 28),Z2623,Z2623⟩,(R Z4247 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4300,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z784 u12 12),Z5334,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1740 100),(R Z6286 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2738,(R Z7356 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z268,(R Z4516 u102 102),Z268,Z268⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5467 u91 91),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2018 71),(R Z6622 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4685,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5714 u102 102),Z1228,Z1228⟩,⟨(R (R u43 Z2212 43) u171 171),(R (R Z6829 u28 28) u68 68),(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3428⟩,⟨⟨Z635,Z5052,Z635,Z635⟩,⟨(R u126 Z1530 126),(R Z5962 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6997 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4343 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,Z5375,Z804,Z804⟩,⟨(R u100 Z1845 100),(R Z6362 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7447 u28 28),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R Z5495 u91 91),Z1047,Z1047⟩,⟨(R u100 Z2062 100),(R Z6716 u68 68),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7734 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z472,Z4715,Z472,Z472⟩,⟨Z1296,Z5765,Z1296,Z1296⟩,⟨Z2295,(R Z6870 u68 68),Z2295,Z2295⟩,Z3501⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5216 u86 86) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u63 63),Z6030,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2521 57),Z7076,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z5401,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z6438,Z1888,Z1888⟩,⟨Z2897,Z7533,Z2897,Z2897⟩⟩,⟨⟨Z334,Z4623,Z334,Z334⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5566,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R Z6764 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4949,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1358,Z5786,Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z6898,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨Z705,(R Z5270 u86 86),Z705,Z705⟩,⟨Z1649,Z6110,Z1649,Z1649⟩,⟨Z2576,Z7196,Z2576,Z2576⟩,(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4432,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z915 u86 86),(R Z5429 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4656,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5612,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2183,(R Z6800 u68 68),Z2183,Z2183⟩,Z3375⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5015,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1447,Z5844,Z1447,Z1447⟩,⟨(R Z2425 u63 63),Z6942,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R Z5301 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6186,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2651 119),Z7278,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z5342,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1753 100),(R Z6310 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7364,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z284,(R Z4535 u102 102),Z284,Z284⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5471 u91 91),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6646 u116 116),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3033 57),Z7674,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z447,Z4695,Z447,Z447⟩,⟨(R u57 Z1242 57),(R Z5734 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2245 43),(R Z6836 u68 68),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3446⟩,⟨⟨Z644,(R Z5198 u86 86),Z644,Z644⟩,⟨(R u126 Z1542 126),(R Z5978 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,Z7023,Z2487,Z2487⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4352 u91 91),Z35,Z35⟩,⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6378,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u119 Z2858 119),Z7470,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 Z321 71),Z4568,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u86 86),(R Z5500 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u100 Z2075 100),(R Z6720 u68 68),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3206 126),(R Z7742 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4724,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5770,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6886,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3519⟩,⟨⟨Z682,(R (R Z5220 u86 86) u91 91),Z682,Z682⟩,⟨(R u127 Z1594 127),Z6046,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4396,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,Z5406,Z869,Z869⟩,⟨Z1908,Z6458,Z1908,Z1908⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7568 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z338 7),Z4632,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5572,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z6768 u68 68),Z2136,Z2136⟩,⟨Z3323,Z7833,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z578 76),(R Z4959 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5823,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2384 126),Z6917,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3635⟩,⟨⟨(R u7 Z714 7),(R Z5274 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),Z6126,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7223,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4447,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),(R Z5439 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7618,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4662,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,Z5636,Z1191,Z1191⟩,⟨Z2188,(R (R Z6808 u28 28) u68 68),Z2188,Z2188⟩,Z3382⟩,⟨⟨Z609,Z5034,Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2437 127),(R Z6961 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3753⟩,⟨⟨(R u71 Z751 71),(R Z5310 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6202,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2657 119),Z7301,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4320 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R Z5363 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u43 Z1776 43),Z6326,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u119 Z2758 119),(R Z7386 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4544 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1028,(R Z5485 u91 91),Z1028,Z1028⟩,⟨Z2038,Z6674,Z2038,Z2038⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7695 u28 28) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z459,Z4701,Z459,Z459⟩,⟨(R u57 Z1250 57),(R Z5740 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2279 100),(R (R Z6845 u28 28) u68 68),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3470⟩,⟨⟨Z651,(R Z5204 u86 86),Z651,Z651⟩,⟨Z1554,(R Z5994 u68 68),Z1554,Z1554⟩,⟨(R Z2503 u128 128),Z7047,(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4359 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z5392,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),(R Z6394 u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨(R u119 Z2863 119),Z7495,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u71 Z326 71),Z4574,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R Z5506 u91 91),Z1075,Z1075⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6725 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7751 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z483,(R Z4934 u86 86),Z483,Z483⟩,⟨Z1336,Z5775,Z1336,Z1336⟩,⟨Z2330,Z6890,Z2330,Z2330⟩,Z3545⟩,⟨⟨Z692,(R Z5243 u86 86),Z692,Z692⟩,⟨Z1614,(R Z6062 u28 28),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z7131 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4203 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4408,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z5412,Z884,Z884⟩,⟨(R Z1920 u102 102),Z6498,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7582,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4643,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5579,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6773 u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3351⟩,⟨⟨(R u76 Z585 76),(R Z4963 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1432 76),Z5830,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2396 u102 102),Z6926,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R Z5287 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6142,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z7248 u28 28),Z2611,Z2611⟩,(R Z4239 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4455,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5457 u91 91) u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1990 7),Z6570,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7633 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4667,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5641,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2195 43),(R Z6814 u68 68),(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3388⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨Z1485,Z5858,Z1485,Z1485⟩,⟨Z2454,(R Z6980 u116 116),Z2454,Z2454⟩,Z3799⟩,⟨⟨Z768,(R Z5319 u91 91),Z768,Z768⟩,⟨Z1717,Z6222,Z1717,Z1717⟩,⟨Z2667,Z7314,Z2667,Z2667⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4296,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R Z5324 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u36 36),Z6258,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7344,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z265,Z4462,Z265,Z265⟩,⟨(R u84 Z998 84),(R (R Z5462 u91 91) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2012 71),Z6602,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4680,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R Z5710 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2206 43),(R Z6822 u68 68),(R u43 Z2206 43),(R u43 Z2206 43)⟩,Z3422⟩,⟨⟨Z629,Z5047,Z629,Z629⟩,⟨(R Z1497 u125 125),Z5869,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6993 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4332 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),(R Z5370 u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1794 100),Z6350,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2809 126),Z7428,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4561,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1041,(R Z5491 u91 91),Z1041,Z1041⟩,⟨(R Z2055 u36 36),(R Z6702 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7718,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z467 76),Z4712,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R Z5750 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6863 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3495⟩,⟨⟨Z663,(R (R Z5212 u86 86) u91 91),Z663,Z663⟩,⟨Z1565,(R Z6014 u68 68),Z1565,Z1565⟩,⟨(R u57 Z2509 57),Z7064,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4364 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z5398,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,Z6422,Z1877,Z1877⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7520 u116 116),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4582,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5548,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2102 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7757 u28 28) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u43 Z509 43),Z4946,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1352,Z5781,Z1352,Z1352⟩,⟨(R Z2342 u125 125),Z6895,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3608⟩,⟨⟨Z702,(R (R Z5263 u86 86) u102 102),Z702,Z702⟩,⟨Z1637,Z6086,Z1637,Z1637⟩,⟨Z2560,(R Z7161 u116 116),Z2560,Z2560⟩,(R Z4214 u86 86)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4416,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R Z5424 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1928,Z6518,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z7592 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4652,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5606 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z6794 u68 68),Z2171,Z2171⟩,Z3359⟩,⟨⟨(R u76 Z595 76),(R Z5008 u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1438 84),Z5840,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2406 43),(R Z6936 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3670⟩,⟨⟨(R u71 Z739 71),(R Z5295 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1680 u161 161),Z6174,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2629,(R Z7254 u28 28),Z2629,Z2629⟩,(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),Z5336,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1741 100),Z6294,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R Z7357 u28 28),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨Z269,(R Z4524 u102 102),Z269,Z269⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5468 u91 91),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6634,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7661,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z436,Z4686,Z436,Z436⟩,⟨(R Z1232 u86 86),(R Z5715 u102 102),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R (R u43 Z2213 43) u171 171),(R Z6830 u68 68),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,Z3441⟩,⟨⟨Z637,Z5054,Z637,Z637⟩,⟨(R u126 Z1533 126),(R Z5966 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2482,(R (R Z6999 u28 28) u116 116),Z2482,Z2482⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4344 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z5376,Z808,Z808⟩,⟨(R u100 Z1846 100),Z6366,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u119 Z2854 119),Z7454,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4565,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R Z5496 u91 91),Z1049,Z1049⟩,⟨Z2064,(R Z6717 u68 68),Z2064,Z2064⟩,⟨(R Z3120 u128 128),(R Z7735 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z473,Z4716,Z473,Z473⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,(R Z6871 u68 68),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5217 u86 86) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u127 Z1583 127),Z6034,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2522 57),Z7077,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4113⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z5403,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6442 u116 116),Z1893,Z1893⟩,⟨(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),Z7540,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5567,Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6765 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z7776,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z573 76),Z4950,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1359,Z5817,Z1359,Z1359⟩,⟨(R Z2347 u125 125),(R Z6899 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),(R Z5271 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),Z6114,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7209,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4440,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z917,(R Z5433 u91 91),Z917,Z917⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),Z7598,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4658,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5614,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2185,(R Z6803 u68 68),Z2185,Z2185⟩,Z3376⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨Z1461,Z5845,Z1461,Z1461⟩,⟨(R u127 Z2430 127),(R Z6949 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5304 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6190,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2652 119),(R Z7288 u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4308,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),Z5346,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1754 100),Z6314,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u119 Z2748 119),Z7383,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4536 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1023,(R Z5482 u91 91),Z1023,Z1023⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7675,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z450,Z4696,Z450,Z450⟩,⟨(R u57 Z1244 57),(R Z5735 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2248 43),(R (R Z6841 u28 28) u68 68),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3447⟩,⟨⟨Z646,(R Z5201 u86 86),Z646,Z646⟩,⟨(R u126 Z1545 126),(R Z5982 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2489,(R Z7025 u116 116),Z2489,Z2489⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4354 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z821 1),Z5380,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z6382,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7474,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u86 86),(R Z5501 u91 91),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,(R (R Z6721 u28 28) u68 68),Z2076,Z2076⟩,⟨(R u126 Z3207 126),(R Z7743 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4931 u86 86),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1319,Z5771,Z1319,Z1319⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6887,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3521⟩,⟨⟨Z683,(R Z5228 u86 86),Z683,Z683⟩,⟨(R u127 Z1595 127),Z6050,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2538 121),Z7101,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4192 u86 86)⟩⟩,⟨⟨⟨Z88,Z4400,Z88,Z88⟩,⟨Z873,Z5408,Z873,Z873⟩,⟨Z1911,Z6474,Z1911,Z1911⟩,⟨(R u119 Z2907 119),Z7572,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4636,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5574,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R (R Z6769 u28 28) u68 68),Z2140,Z2140⟩,⟨Z3325,Z7834,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z579 76),(R Z4960 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5825,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2386 126),Z6920,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨(R u7 Z716 7),(R Z5275 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),(R Z6130 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2607 u116 116),Z7232,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4231 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4448,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R Z5440 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6554 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7619,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4664,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z5638,Z1196,Z1196⟩,⟨(R u43 Z2191 43),(R Z6809 u68 68),(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3384⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5853,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2441 127),Z6965,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3754⟩,⟨⟨Z754,(R Z5314 u91 91),Z754,Z754⟩,⟨(R u65 Z1703 65),Z6206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2658 119),Z7302,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4328 u91 91) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R Z5366 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1777,Z6330,Z1777,Z1777⟩,⟨(R u119 Z2761 119),Z7405,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4545 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1030,(R Z5486 u91 91),Z1030,Z1030⟩,⟨Z2044,Z6678,Z2044,Z2044⟩,⟨Z3071,Z7698,Z3071,Z3071⟩⟩,⟨⟨Z460,Z4702,Z460,Z460⟩,⟨(R u121 Z1268 121),(R Z5741 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2281 76),(R Z6849 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3471⟩,⟨⟨Z652,(R Z5205 u86 86),Z652,Z652⟩,⟨Z1555,(R Z5998 u68 68),Z1555,Z1555⟩,⟨(R Z2504 u128 128),Z7056,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4360 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5393,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z6406,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨(R u119 Z2864 119),(R Z7502 u28 28),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 Z327 71),Z4576,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z5519,Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z6728 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u119 Z3254 119) 127),(R (R Z7752 u28 28) u116 116),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z484,(R Z4935 u86 86),Z484,Z484⟩,⟨Z1337,Z5776,Z1337,Z1337⟩,⟨Z2332,(R Z6891 u28 28),Z2332,Z2332⟩,Z3546⟩,⟨⟨Z693,(R Z5245 u86 86),Z693,Z693⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6066,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),(R Z7133 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4204 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z5413,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1921 u102 102),Z6502,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4644,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5582,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6780 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3352⟩,⟨⟨(R u76 Z588 76),(R Z4964 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5833,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2401,Z6927,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z5290 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z6146,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2612 u116 116),(R Z7250 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4240 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4456,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5458 u91 91) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1992 7),Z6574,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7634,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),Z5644,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2196 43),(R Z6815 u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3390⟩,⟨⟨Z623,Z5042,Z623,Z623⟩,⟨Z1487,Z5860,Z1487,Z1487⟩,⟨Z2459,Z6983,Z2459,Z2459⟩,Z3800⟩,⟨⟨Z772,(R Z5320 u91 91),Z772,Z772⟩,⟨Z1720,(R Z6226 u116 116),Z1720,Z1720⟩,⟨Z2668,(R Z7322 u28 28),Z2668,Z2668⟩,Z4287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37630 ok37630)
