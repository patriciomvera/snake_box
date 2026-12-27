import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s15755 : Store4 := (node (node (node (node (node (lf 155653) (lf 1062944631225090188) (lf 6376071249) (lf 94566053756972)) (node (lf 7526974222789667537028) (lf 12953526453) (lf 2007267) (lf 105561170247744)) (node (lf 14497022112) (lf 14564253893) (lf 3277079) (lf 16443179028)) (node (lf 12013838499) (lf 16040714443) (lf 100064887242806) (lf 114361557975048))) (node (node (lf 1597603) (lf 1958063) (lf 55531981545509) (lf 918833288083767348)) (node (lf 1695919) (lf 1581231) (lf 7986798679) (lf 981901275053113428)) (node (lf 1286173) (lf 120410416455883) (lf 3244331) (lf 134702523777060)) (node (lf 11611185315) (lf 5839151123) (lf 9060679766) (lf 828753601639006240))) (node (node (lf 319495) (lf 3691421747) (lf 129207851638955) (lf 918834387595395126)) (node (lf 11879587985) (lf 4765294659) (lf 16577847519) (lf 119853613351002)) (node (lf 6375612447) (lf 44535388872717) (lf 3162443) (lf 134702523826218)) (node (lf 101166882275492) (lf 134154714497220) (lf 7822230220953321111580) (lf 891813892698193962))) (node (node (lf 1400971) (lf 29140480991253) (lf 13503521126143666798638) (lf 954865383637680186)) (node (lf 46732801187861) (lf 46734412128261) (lf 3326217) (lf 134701180551176)) (node (lf 35736342732817) (lf 1695823) (lf 94567328956460) (lf 134705074077790)) (node (lf 8633913990596238000266) (lf 51683154083914) (lf 1053928082765594652) (lf 8633913990596238000266)))) (node (node (node (lf 548899) (lf 3288719399) (lf 6308954192) (lf 94566053888044)) (node (lf 385041) (lf 1531963) (lf 2023635) (lf 112158239801420)) (node (lf 50031738724379) (lf 1777863) (lf 3244315) (lf 1103500666028621846)) (node (lf 15235113123) (lf 1712209) (lf 105562176798784) (lf 828755799320117260))) (node (node (lf 2483101701) (lf 62125695672337) (lf 6778552356) (lf 981883680853770292)) (node (lf 2214731789) (lf 1532063) (lf 8121139288) (lf 1053958869091172436)) (node (lf 18143888187405) (lf 129207314784459) (lf 3309873) (lf 1103500666968145956)) (node (lf 810742502000967812) (lf 14698569923) (lf 8053882887) (lf 828759099465662500))) (node (node (lf 1630343) (lf 3959873587) (lf 1062978719843958954) (lf 981884780365398070)) (node (lf 1204243) (lf 13624713411) (lf 2105537) (lf 119854821408858)) (node (lf 10805829787) (lf 43985633050636) (lf 3342673) (lf 1103503965905731626)) (node (lf 90068884478223274941366282) (lf 52232775721031) (lf 837755300651417628) (lf 909834889216999492))) (node (node (lf 80999653353768227677749252) (lf 3557064724) (lf 62129856716849) (lf 102262635282490)) (node (lf 10182981059645083369476) (lf 14295802051) (lf 3162383) (lf 16443179016)) (node (lf 10805829789) (lf 7449747535) (lf 98964099989511) (lf 1103500669249847366)) (node (lf 26941055131661) (lf 122610245066955) (lf 810742498980167724) (lf 26941055131661)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 1859683) (lf 819754093999734836)) (node (lf 1302673) (lf 32438948806682) (lf 1728691) (lf 1053954471044661324)) (node (lf 102814874558611) (lf 118761216065732) (lf 3195173) (lf 1103473178908606496)) (node (lf 55528357404707) (lf 14027448525) (lf 116557561380948) (lf 909828289194442764))) (node (node (lf 2483200005) (lf 11216124835161333678096) (lf 61030076604459) (lf 98964100268084)) (node (lf 3288473609) (lf 532528) (lf 2105589) (lf 119854284357718)) (node (lf 87971467575436) (lf 8043708269824413548682) (lf 3195205) (lf 1103478676869480486)) (node (lf 12282290339) (lf 48933972369429) (lf 9060679782) (lf 882806693175001126))) (node (node (lf 145136138895364) (lf 12550840499) (lf 15906480301) (lf 981884782378696758)) (node (lf 10403111059) (lf 14161633475) (lf 3227907) (lf 128650914381926)) (node (lf 10671579287) (lf 130305886871693) (lf 3309935) (lf 1103490772168654896)) (node (lf 102815948431523) (lf 52232641372183) (lf 954848890963263516) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 1499191) (lf 974947) (lf 954868682172563520)) (node (lf 12282159251) (lf 954875284410613892) (lf 3293455) (lf 134704133701640)) (node (lf 12953329809) (lf 6375989319) (lf 837769595577647158) (lf 1103512765488545886)) (node (lf 26391299260428) (lf 122060489179290) (lf 837764096744439852) (lf 26391299260428)))) (node (node (node (lf 1335435) (lf 1433771) (lf 7181492323) (lf 837768494790950964)) (node (lf 1433739) (lf 102816351084699) (lf 2023543) (lf 116555078352980)) (node (lf 6862900449933387776138) (lf 99739700883462732043010058) (lf 3227943) (lf 1103496268653133856)) (node (lf 10773132750418740527108) (lf 5839167571) (lf 116557561659476) (lf 101166210138132))) (node (node (lf 13221601413) (lf 11879686289) (lf 131407546245323) (lf 1053941276905127988)) (node (lf 5436219409) (lf 12953460897) (lf 2105591) (lf 8053882966)) (node (lf 10738704524) (lf 1679437) (lf 3227975) (lf 1103496269055787046)) (node (lf 1515687) (lf 48384216547348) (lf 128652189565034) (lf 972878685722574886))) (node (node (lf 352267) (lf 12282388627) (lf 62129856929871) (lf 1053942376416755766)) (node (lf 14161240211) (lf 46734412128323) (lf 3211529) (lf 16441835528)) (node (lf 14966579351) (lf 936861435992506508) (lf 819740903416971292) (lf 134703463465030)) (node (lf 129205167022243) (lf 8120901717) (lf 981870488727535644) (lf 129205167022243))) (node (node (lf 112710479093893) (lf 9076626847213796245654) (lf 811059) (lf 105559962189888)) (node (lf 14564139159) (lf 12027736550504384708614) (lf 3326229) (lf 134702523580428)) (node (lf 2885984291) (lf 14966989007) (lf 981884783653765174) (lf 765702099425329160)) (node (lf 130303739076749) (lf 6376054815) (lf 954857684774584364) (lf 130303739076749))))) (node (node (node (node (lf 286725) (lf 1062946280693858444) (lf 6376071201) (lf 981879283612598316)) (node (lf 7527046280383705464964) (lf 12953526453) (lf 2007251) (lf 954875276960628812)) (node (lf 1269787) (lf 1630405) (lf 3326231) (lf 1103469879702585366)) (node (lf 15235063971) (lf 14966972615) (lf 102262634921991) (lf 828747003226963980))) (node (node (lf 7158066364012550996100) (lf 1450033) (lf 6778798148) (lf 954862082821095476)) (node (lf 7600842271574581133446) (lf 1581215) (lf 7986798647) (lf 116555749556308)) (node (lf 18143888236565) (lf 129206509478091) (lf 3309867) (lf 1103489671851704356)) (node (lf 12148121765) (lf 14698586323) (lf 9329115222) (lf 7674593220167616217120))) (node (node (lf 581639) (lf 3959857203) (lf 1071986469458690250) (lf 954863182332723254)) (node (lf 14027071633) (lf 5033730115) (lf 2023647) (lf 119854821310554)) (node (lf 2080595991) (lf 43985633099844) (lf 3244363) (lf 1103489672254357546)) (node (lf 1400875) (lf 134154915848388) (lf 810733700605444124) (lf 1071957877793341482))) (node (node (lf 1663115) (lf 3557179428) (lf 16040943823) (lf 102262635151418)) (node (lf 46732801122309) (lf 11953868503918561476612) (lf 3178765) (lf 134701314785288)) (node (lf 4362346525) (lf 5436465227) (lf 94566053412875) (lf 134706147819630)) (node (lf 8633913991695749628042) (lf 51683154083866) (lf 85769960947740) (lf 8633913991695749628042)))) (node (node (node (lf 77978150488493595035746308) (lf 7449485359) (lf 6308954144) (lf 1053936878858616876)) (node (lf 647215) (lf 3959832618) (lf 2023603) (lf 981896877006602316)) (node (lf 85231410240267290920763402) (lf 1712325) (lf 3277083) (lf 134702523695130)) (node (lf 8338730055520019054755) (lf 7583965263) (lf 105562176946240) (lf 828759097855049740))) (node (node (lf 4630585349) (lf 62126769446929) (lf 61029808136231) (lf 98962892308532)) (node (lf 3288473613) (lf 1499311) (lf 991350) (lf 116556286525524)) (node (lf 17594132414476) (lf 129206509461699) (lf 3326257) (lf 1103503965503078436)) (node (lf 10846928735012479320070) (lf 14698569875) (lf 9060679780) (lf 936849888569327652))) (node (node (lf 1188959098322862084) (lf 3691405347) (lf 1071985919098699946) (lf 100062269718582)) (node (lf 1543675923) (lf 14161584323) (lf 3162371) (lf 8053899364)) (node (lf 10805829783) (lf 114912724082885) (lf 3318163) (lf 1103512761998884906)) (node (lf 90068884532267569981440010) (lf 52232775720983) (lf 864776898415689756) (lf 936856486981271620))) (node (node (lf 81000833945388945089052676) (lf 1098979476296319140) (lf 7584202832) (lf 1053944575440011322)) (node (lf 47832447049751) (lf 14295867589) (lf 3211535) (lf 134703328296968)) (node (lf 12953329823) (lf 5302214727) (lf 98965107179572) (lf 1103512763877933126)) (node (lf 24741897609229) (lf 122610245001371) (lf 819749695953223724) (lf 24741897609229)))) (node (node (node (lf 1597573) (lf 11879702699) (lf 6913040483) (lf 8633895980591412068404)) (node (lf 1433745) (lf 12550824107) (lf 1108019663920054450) (lf 112158240014412)) (node (lf 120407060603027) (lf 1663051) (lf 3309861) (lf 1103478676466827296)) (node (lf 55528894275619) (lf 14027432081) (lf 116556286296071) (lf 936849886958714892))) (node (node (lf 4630683653) (lf 11216124835161333661712) (lf 60480320979018) (lf 981883682867068980)) (node (lf 5435957257) (lf 532512) (lf 2105581) (lf 119854821228630)) (node (lf 10738704538) (lf 8634004080183119200394) (lf 3227973) (lf 134702523793446)) (node (lf 819750800901554310) (lf 46734814781461) (lf 8053899275) (lf 891813892429758502))) (node (node (lf 145136608681990) (lf 12148170915) (lf 130307833036972) (lf 100062404050998)) (node (lf 12013723795) (lf 15235375299) (lf 3260675) (lf 8053981286)) (node (lf 1302683) (lf 114912724033677) (lf 3252619) (lf 1103496269726875696)) (node (lf 129204227498147) (lf 1777753) (lf 85768618557468) (lf 129204227498147))) (node (node (lf 112710479126669) (lf 64874877435926) (lf 974931) (lf 105559827857472)) (node (lf 819742003734659206) (lf 1630279) (lf 3178773) (lf 134704670638088)) (node (lf 864779649745649808) (lf 7449731143) (lf 954863185889493046) (lf 738667307118723080)) (node (lf 97318390292621) (lf 120410617757850) (lf 864785694508711980) (lf 97318390292621)))) (node (node (node (lf 1597579) (lf 16040452267) (lf 6913024035) (lf 864790092555223092)) (node (lf 1695883) (lf 102816283967642) (lf 8121147495) (lf 1053958868151484500)) (node (lf 8043492070650799079562) (lf 99740291179273090748661770) (lf 3309863) (lf 1103512761327796256)) (node (lf 10773348927599370608674) (lf 6107603027) (lf 119856096297046) (lf 828753600967917590))) (node (node (lf 13221798021) (lf 12953460881) (lf 130307900137643) (lf 98964100481076)) (node (lf 10805715085) (lf 17248559265) (lf 17248936159) (lf 8053899350)) (node (lf 1302559) (lf 44535388921925) (lf 3260743) (lf 1103500667102363686)) (node (lf 1450149) (lf 46734747664404) (lf 9329115248) (lf 999900283486847014))) (node (node (lf 614411) (lf 12550824099) (lf 62129856897103) (lf 100063612108854)) (node (lf 945853788618670227) (lf 55530505150531) (lf 3227913) (lf 134700240912392)) (node (lf 1826975) (lf 1062963875027697804) (lf 85769960259591) (lf 134703731900490)) (node (lf 6862972516324592599178) (lf 1777877) (lf 85769423978524) (lf 6862972516324592599178))) (node (node (lf 112711552835717) (lf 12416639157) (lf 679987) (lf 105561170149440)) (node (lf 14564139169) (lf 13893165251) (lf 3162391) (lf 134701180551188)) (node (lf 3422855203) (lf 16040730831) (lf 100064618659894) (lf 792723697592205320)) (node (lf 792728653582860428) (lf 14967070927) (lf 954857687056285740) (lf 792728653582860428))))) (node (node (node (node (lf 548869) (lf 1433647) (lf 6376005665) (lf 981879284820557868)) (node (lf 7527046286980976582794) (lf 1515701) (lf 2007219) (lf 954875279242330188)) (node (lf 32437673631771) (lf 14564335815) (lf 3162395) (lf 1103478675795738646)) (node (lf 11476983971) (lf 16040714439) (lf 102262634921995) (lf 828752500785184780))) (node (node (lf 872488965) (lf 62126769446959) (lf 6778798116) (lf 954862084565925940)) (node (lf 1187857) (lf 1532087) (lf 7986667575) (lf 116556286427220)) (node (lf 18143888236557) (lf 120410282221763) (lf 3178801) (lf 1103490771363348516)) (node (lf 11611185285) (lf 14295916739) (lf 119854821228555) (lf 828753601907441700))) (node (node (lf 1237127) (lf 3557187619) (lf 1071986469458690218) (lf 954863183272247350)) (node (lf 14027202705) (lf 5033746499) (lf 1958111) (lf 119854821326938)) (node (lf 6375596059) (lf 43985633099788) (lf 3244369) (lf 1103490771766001706)) (node (lf 58827831877675) (lf 52232775721043) (lf 810733702887145500) (lf 891813893100847152))) (node (node (lf 1155085) (lf 3557179412) (lf 16040943791) (lf 981886981401952314)) (node (lf 10182836931262867980292) (lf 11953940561512599404548) (lf 3195149) (lf 134701583253512)) (node (lf 4362346513) (lf 5436465223) (lf 94567329103916) (lf 1103500669115629636)) (node (lf 1417261) (lf 51683154018330) (lf 6715425585324827770924) (lf 1417261)))) (node (node (node (lf 1138821) (lf 3154468903) (lf 6308888608) (lf 94566053969964)) (node (lf 81605370723245044590002182) (lf 3959832602) (lf 1859795) (lf 112158239916108)) (node (lf 85232590831888008332066826) (lf 1777861) (lf 3293467) (lf 1103496268250480666)) (node (lf 1351717) (lf 7583965261) (lf 105561169854475) (lf 882806691430170636))) (node (node (lf 1409392645) (lf 11215908654132681342992) (lf 531485236082262086) (lf 1053941275965440052)) (node (lf 5435957261) (lf 864793395251757214) (lf 8121139288) (lf 119853479051350)) (node (lf 17594132365324) (lf 129207314800843) (lf 3350935) (lf 1103512761596231716)) (node (lf 10847144907794593103878) (lf 1744981) (lf 8053882891) (lf 828755801064947750))) (node (node (lf 1188959098322862084) (lf 3691405331) (lf 15906726093) (lf 1053942375477067830)) (node (lf 1812111379) (lf 15235326147) (lf 3187075) (lf 128650914381924)) (node (lf 1319071) (lf 114912724082829) (lf 3162479) (lf 134702523875376)) (node (lf 102816082665643) (lf 65426915254343) (lf 918820093944234012) (lf 936859785516154954))) (node (node (lf 81000834017446539126980612) (lf 134152768102578) (lf 7584202800) (lf 102262635364410)) (node (lf 10256632915856606773254) (lf 14295801989) (lf 3244303) (lf 134703462531080)) (node (lf 10805813393) (lf 6375989323) (lf 98964099989515) (lf 1103503968992739416)) (node (lf 26941055082509) (lf 122060489244874) (lf 8633895976193365557292) (lf 26941055082509)))) (node (node (node (lf 1335431) (lf 1450159) (lf 7181475939) (lf 819754096281436212)) (node (lf 1695889) (lf 12550824091) (lf 2007253) (lf 981901273039814740)) (node (lf 120409073885339) (lf 58829979623499) (lf 3162407) (lf 134702523744288)) (node (lf 55528894341157) (lf 114912791199888) (lf 116557293224020) (lf 1071957875780075532))) (node (node (lf 4630814725) (lf 11879702701) (lf 60480320978986) (lf 98964100382772)) (node (lf 3288604689) (lf 4362469408) (lf 2007277) (lf 6845923414)) (node (lf 87971467575436) (lf 8634058124478226456714) (lf 3342661) (lf 1103489671985922086)) (node (lf 1368229) (lf 48933972254741) (lf 9329115238) (lf 909828290939273254))) (node (node (lf 106507) (lf 12148170899) (lf 1957999) (lf 100063612010550)) (node (lf 14161207443) (lf 8338874188302428700867) (lf 3318163) (lf 128650914431082)) (node (lf 14966579355) (lf 130305886822541) (lf 3187075) (lf 1103500667773452336)) (node (lf 129205167038635) (lf 5973401685) (lf 85768752775196) (lf 129205167038635))) (node (node (lf 112711552868493) (lf 12282388631) (lf 974899) (lf 105561170034752)) (node (lf 12416458903) (lf 12027664488512300269574) (lf 3195157) (lf 134705073340424)) (node (lf 1335331) (lf 14027448523) (lf 100064618528822) (lf 765688905285599240)) (node (lf 130303739125901) (lf 1826911) (lf 918828887755554860) (lf 130303739125901)))) (node (node (node (lf 1335443) (lf 1433767) (lf 15772442819) (lf 918833285802065972)) (node (lf 1433759) (lf 1581243) (lf 8121147479) (lf 116555749441620)) (node (lf 8043618172539944263818) (lf 99740291233317385788735498) (lf 3326247) (lf 1103473179177041956)) (node (lf 10773348923200854310916) (lf 6107619411) (lf 6845808651) (lf 828750302701420570))) (node (node (lf 73735) (lf 864788446912544912) (lf 131407411962059) (lf 837769594302578742)) (node (lf 11879456909) (lf 141300197630113) (lf 2105583) (lf 128650914381910)) (node (lf 2214846491) (lf 44535388921869) (lf 3293511) (lf 1103503965637296166)) (node (lf 1515685) (lf 1098997070630109380) (lf 774704905868115996) (lf 1071957877524906022))) (node (node (lf 1155211) (lf 12550824083) (lf 62129856897071) (lf 864793391090106426)) (node (lf 29139004465171) (lf 55531042021443) (lf 3260681) (lf 134700509380616)) (node (lf 1318945) (lf 1062962225558880396) (lf 85769960259595) (lf 134704134553680)) (node (lf 8633859947400709554314) (lf 1794139) (lf 85769960849436) (lf 8633859947400709554314))) (node (node (lf 112711552966797) (lf 12416639157) (lf 64877763379250) (lf 105561170165824)) (node (lf 12349341846) (lf 113263053914246) (lf 3211543) (lf 134701314785300)) (node (lf 2886000675) (lf 13893198023) (lf 100064618807350) (lf 101166210138120)) (node (lf 1062946280693907620) (lf 14967070879) (lf 981879282807259180) (lf 1062946280693907620))))) (node (node (node (node (lf 548883) (lf 3288719403) (lf 5973352481) (lf 94566053871660)) (node (lf 253969) (lf 1581241) (lf 2023651) (lf 112156897624140)) (node (lf 32437539397651) (lf 1712327) (lf 3195163) (lf 134702523662358)) (node (lf 12013887651) (lf 16040845519) (lf 102263910498362) (lf 828753600296828940))) (node (node (lf 1409359877) (lf 62126769446957) (lf 55531914428452) (lf 954862085102796852)) (node (lf 1140957193) (lf 1532079) (lf 2023607) (lf 116556286443604)) (node (lf 15944730714125) (lf 129206375243971) (lf 3244337) (lf 1103496268921569316)) (node (lf 12148056197) (lf 14295916691) (lf 119856096542810) (lf 828755800930730020))) (node (node (lf 1368199) (lf 3557187603) (lf 1071986469458493610) (lf 954863184614424630)) (node (lf 936845490254913676) (lf 6644359235) (lf 140753999085790) (lf 1053962167626055770)) (node (lf 6375596055) (lf 42336164282380) (lf 3293521) (lf 1103496269324222506)) (node (lf 90067113590792198824411146) (lf 48934106587207) (lf 819740902141902876) (lf 1071957878195994672))) (node (node (lf 42334217805837) (lf 29140413874196) (lf 131407344681134) (lf 102262635266106)) (node (lf 10182981046450943836164) (lf 13758931139) (lf 3244301) (lf 134701985955848)) (node (lf 10625612834976808796176) (lf 6376005711) (lf 954862082686615559) (lf 1103512763743715396)) (node (lf 26941055131685) (lf 50033282596890) (lf 810742496698466348) (lf 26941055131685)))) (node (node (node (lf 1204357) (lf 7449468971) (lf 5906235424) (lf 7822239241346715402292)) (node (lf 1187979) (lf 3959767066) (lf 1859763) (lf 112158239932492)) (node (lf 102815008792731) (lf 1777873) (lf 3244321) (lf 1103472079396962336)) (node (lf 29140078338083) (lf 12396716465226540220432) (lf 112159515148364) (lf 891813890684928012))) (node (node (lf 2483134469) (lf 11216124826914795126800) (lf 1925227) (lf 98963563397172)) (node (lf 2214731785) (lf 1581121) (lf 991320) (lf 1053962166686400598)) (node (lf 88521223397517) (lf 129207314768067) (lf 3178821) (lf 1103475378334548006)) (node (lf 10847144912193109417990) (lf 48933972369477) (lf 9329115236) (lf 828759099599880230))) (node (node (lf 1188959098322862084) (lf 12282405043) (lf 15906726061) (lf 100063611895862)) (node (lf 1812127763) (lf 13624729795) (lf 3195139) (lf 8053981284)) (node (lf 14966595743) (lf 112713566560397) (lf 3285391) (lf 1103489672657010736)) (node (lf 129204361732267) (lf 48934106488855) (lf 954848888681562140) (lf 1071971072872398928))) (node (node (lf 86321394720901) (lf 134152768102564) (lf 7583957040) (lf 918839885153534016)) (node (lf 10256777031044682629126) (lf 117111747289221) (lf 3260687) (lf 134703730999304)) (node (lf 12953329821) (lf 7449731147) (lf 98965375615028) (lf 1103512765085892696)) (node (lf 24741830492172) (lf 122060489244826) (lf 819749698234925100) (lf 24741830492172)))) (node (node (node (lf 1204363) (lf 11745452199) (lf 6778806339) (lf 837768492509249588)) (node (lf 1302667) (lf 12550758555) (lf 2007221) (lf 116554944135252)) (node (lf 120409073868947) (lf 58829174300739) (lf 3211559) (lf 1103492970118201376)) (node (lf 55528894275589) (lf 1728595) (lf 116556286296075) (lf 101165404733460))) (node (node (lf 11074117765) (lf 12953460909) (lf 58830449360938) (lf 98964100399156)) (node (lf 5436088337) (lf 4362469408) (lf 17181868268) (lf 128649974808662)) (node (lf 10537353356) (lf 8634058124478159274122) (lf 3162439) (lf 1103490771497566246)) (node (lf 1450151) (lf 48384216547396) (lf 128650914381835) (lf 936849888703545382))) (node (node (lf 221195) (lf 12550856883) (lf 62129856929895) (lf 100063612026934)) (node (lf 12013756563) (lf 1613893) (lf 3178761) (lf 134699569741832)) (node (lf 1302679) (lf 1062963875027697860) (lf 3219847) (lf 134703329247300)) (node (lf 129205167055019) (lf 8120901719) (lf 85769960734748) (lf 129205167055019))) (node (node (lf 95118293049477) (lf 12282290327) (lf 811091) (lf 981890279936835648)) (node (lf 14563942551) (lf 12027736546106338197510) (lf 3277077) (lf 134706147213320)) (node (lf 2617548835) (lf 14027448519) (lf 100064886964278) (lf 792710503452475400)) (node (lf 130304007577741) (lf 6376087639) (lf 918828890037256236) (lf 130304007577741)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 15772442787) (lf 918833287546896436)) (node (lf 1695903) (lf 1581239) (lf 8121147447) (lf 116556286312532)) (node (lf 8043618172539877081226) (lf 113813212455107) (lf 3162411) (lf 1103475378200330276)) (node (lf 10773348927599370608644) (lf 5839151171) (lf 8053768199) (lf 828753601236353050))) (node (node (lf 188423) (lf 1466419) (lf 131407411765419) (lf 864791192066850870)) (node (lf 14026940557) (lf 1153027619828400288) (lf 2105567) (lf 8053981270)) (node (lf 2214846487) (lf 42336231399437) (lf 3342663) (lf 1103512761730449446)) (node (lf 1515697) (lf 134154915848402) (lf 7527082315773431414812) (lf 828759099868315690))) (node (node (lf 1269899) (lf 1482805) (lf 61030076833839) (lf 918836586618650682)) (node (lf 46732801122323) (lf 55531042086981) (lf 3293449) (lf 134700912082952)) (node (lf 4362346527) (lf 1062963875027648652) (lf 85771236081692) (lf 134704671424600)) (node (lf 8633913991695816810634) (lf 52232909840411) (lf 85769960865820) (lf 8633913991695816810634))) (node (node (lf 6346382602072256233604) (lf 1515703) (lf 2023669) (lf 1053947873974894656)) (node (lf 14497022102) (lf 14027382981) (lf 3227927) (lf 134701985955860)) (node (lf 11476967587) (lf 14966972619) (lf 100063611633675) (lf 792726996127137800)) (node (lf 1062946280693907596) (lf 122610177917086) (lf 1053936877918928940) (lf 1062946280693907596))))))
set_option maxRecDepth 524288 in
private def p15755 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x166c3ef859187ae16422cdc24911ce0a3408487df07ae166a477c3d90fbe0f64254849d0aed15c62b888ed893e12aa475c24104c923a602e805f026d11ce1ec847291cf018c02f88e091cb038413248e3882a071418a843691c30e8c1f948df873a1f8246ec23703f5236e12488da8f3b1054212479780ba017c3ce878302521e5a46dc1090519209e012804b104e0c6a46cc017012e03ca46bc039010523560e2828a91a7061c0c4849291a3124c0c4829a89e3016410384f0919f01040bb84ca919b016c1b684e8919705dc0cc48c98182231e0a680a2918b0304461c14f014523060bf81da917f053410a82b9055922f61cd83e29177105421348b9915e028c02f829a916f089c158486790ce06ba45ac1e7038d22ce01288b1867a01aa085c143019e042a425c033109522be0308219014513d61da804b09ea039a456c4cf09b122ae103817903ce0722118c469046122a60a880d101e5229e0a9829704320ab2452c2970ffd07de0fb80bd0105228e03e813891430e641ea83b8913f104c23e489d8826109244dc237057d2266141826c877b0e8c1de4897817e0e5244ac3a3077d224e128829a91230e8c1e0488f850609ba446c07d1117045409b488983aa0a6a443c32907d9221616b83bc8b6704541f74473877211cc254459d8b661674441c49d095922061d183ec90ff11fc25b44398872131a43ec1d5088921ee24e84a890f3125425b487782fe07721a2c38d068921d602b80550257058c0954873882a10da438c05d0176028a437c0390101153e0a780c30a9d21b6094806890d700ac434c2f710cf20dc025486588a20d7206cc119023a03641f64843883e210a431c3dd07fd218610a823c857b0af425b485f82ee20a440d81aa849f093c135485d86ce13a242dc0250682012c42cc82700d5215e226844890a3029c42847f182b61fc242ac2c1035d0e0e1c180488fe308843f848538a0a0432428c0250095213e121828a909b0924146484b876a039a298c53108c1212613882890559155e058855690730b0417b4831889a12da417c289055e0ab2416c82f00950b3616682cb092507e601b81f906aa020a412c14509d1155e2348369071d155612082628aa7209417b4551817220e2027c043009d013602a804c8a9b04fc416431b80aa20c2028c03d00a1042e02b810a835701040d5406d80aa01b20e4c0590391043602b810c85f3010c17c42f780860bda034c05500d10bd602d831a835f010c17a40ef808206ba01fc03f01dd0c6602d831880d70154035454b871a0d0a0e5c05903950c7602d831c89a3154c26844e98aaa13a2265c555099515262aa854c8a8315542a0452d8a5a152229ac52d0a6914c62a585508a27152c28944cf8aae133a288c5570a61134e2ab85108017134c00544d189a2002a267c4cf0015132e265800a81db033c01f80ec908b04f442247ff80c21ffa198c0630661020e02e80828667018c19941b3808e06ca0f1c06103c5076e03081da83bb01840ee41df80c2077a3f2c0610fc9078603081e0877f12541df40f3808a03ca040c05d010101fe02e807e810b017404243c3892a0f0a1dec49507790f0624a83c084db125c136426f892e09ba135c49704d5046e02f811a8233017c08c47d5808e1f52423c4a308f9211602b80cd0246042a421c41d00450bf622881fc809700f4025404980920bf2420c44f03fd14162aa8504907f015405581ed005e01a241ec24308f913be01082f0835b01040d6408d89de023241dc39908f9153e1bc80a289ef153c27b483988d20e3a41bc53709ad20d6030821301450cd603183349067129423e4831804a01b2417c4db0a4120b601e80ee89d313a40464829807a20a2293c4db0a4d20ae0578053807a014a414c0290095204e01e881289d7002c04684eb099d148e2a585228a67154c299453f8a5a14fa026c03d014e01a4026882789b6139a411c39d07ee0f8a0e3c059038d13c6278808c903f090c132453d84860a4227ac4f50aae1362292c2430519147e12182628a37155428f45198aa6146228ac50f09b7154c26d44e58aae139226ac525045d13360208822809f145428d84cd09aa135c29e804e89db13b4046404f903e013a29cc5530a71209628d854b0a79208e0be81ac9043018c1ba80a289ff154c27f452989aa14a240fc00505ed13ee2aa84fa9027012c046881309ad142e2a7850a9037206c28a40ed828603b240ec5550a29141e2ab85068a6f155429b44eb8aae13aa08ec05f0239206e2aa84d69033155c27a4817882a10ca40ac22d0a4b023429288138aaa13a2408c38906ad047e02f811e901f126c255423b82e208ec15f480d893612a2403c497100d202e11182b0895b0f5c256480987320ee2403c24f04d920160b6813290070e741f1480182c60aca3ffc21903b51ff6171800b0a5e155426547fb889a0ca41ab47f987320eda3f5c2cf0fd50cde031837d059e0cda3fbc497050209aa3fac091012a0ffa3f9c4c9096d14062a785008fe30e1c05147ef86f21fb60a783fe813b02740b947eb80c60df4198434b80c60b241a5837506611fa624184b68fcf0c541f047e5830a076a3f1c451096d1f8618a83e68d3b0f5c1ec869c8fbf127c25647dd874a0e9c01147db88ea098a3ecc22708dd1f5e124828a8fab061410b81b28fa70fdc3e8c39d07c1) (q (ReplayFast.packedGroup 6 0x10844d2491d933e0e6c48e855510660654300491d8c9e27ac1fb883b820626c420540798c6218cc49983f7081622f40ae89e8802b1a6c4f082a513da268c4f0869b13da0a9420a8015032a180441d85ee802b0454152869b123a155432085810afa0054248807907e527b615286150c6224cc31c84a5073210541db847d05be08fc00a86208d3727844f684af07ae188c34d897f0bf1005608a801493db17ec3138195054a155432349eb8c9e279e411865085df04541d1801507e60bbc4f34079822a0c9403c89c083df06540f74833848220ca41dc241094a20ea4f4c103026523461ea8976881f0e3420741dd91a207724f3c3251381272e0ca895b84c611e42124321882a10d2175c2eb1371005619089cb03ba0a6c00a82190552256c051432187f60c841f8439386fe0ffa1c8c3910725238608a88e086870c541a1445388a612da4f2c241073a20ca4f1c38707fd278612889de90230c4c40849df850a09b24eec039026d276e1fb855893b303ec09949d786fe0cca4eac11512ca04ca4e9c38907ea10224e8c28702011a0e1eb8682842f0c541a18347080207ac10b83e0939f04cc09b80bb010501e603c8136939b0de419083569397017c00c81dc939301941a44805900a235c09b46118c660f5c31444a98c2212a24e3c41908ae10d2308c49f093a18424e2c3f50815270e18a854a9383096c12e8022937f04dc0ee88050022020a4dec3f70fcd26ee1c6846a93730f6c1e149b787a60f0a4dac39707812616113898483df07bc4d9c065026d26c60ae81329337089c4cd49af844e11b24d6c22713570e3423749a9832a22724d3c38d125d26962aa865892130b5c48483c29347182c4be8658934306544cc499f8ca225f4302499d8fa61ae20eec29b043207724cdc163056d2666213899785ae0f024cac18d0f39264e1ed83be93231f7c4c7c3d3077d26361eb869a9307088c4c1498b873a1a7a2f6c7df032a17b24c4c39b0d670e64359498782de04e24c2c2b703e204a4134495b80e6256a096c0650259260e0ae82b693030654131497f832a1e724bec1950aa90b4e16882d292f700dc04045cf87ae173a49ac22303f90eee07083ba822f0eac08b83ee877724d41dd497992861ae24bbc39912eb0b7c1db497380ee04da4b8c241073a11f24b7c15302351abe1eb86ae92db12543f942ef85de0f02442c3d3110925ae1eb87de92d3040c29e49678482099a1c9c393014525960ae82b292c70f5c34b496187aa1ae24afc1690145257616b878292b705b409a49598992131a4abc0e1103d25561fb840a8c271f7c309495387b212ba3e2c7c5095525461cc894f882624424a6c1630259252e20988478482211a4a4c1630815251e0e1884e928b08dc101494381c2228249fc3d5127d11ce0708472928320042f0493f81c20ee249ec5e301c21aaa49dc0e104d1085e23b8436830b061410b81e29273058c3404149829205ca49bc3b9126b11ec132493387b20f54318493187321e22497c163081d242e05a890a91df02cc4774533858614ca118c0b9046115461b485509227113c4894905805e2412465c0291195232610a88c890db00b4436485b815a216a48bc363122d13c60aa84f080d700b4035431b814e0c6a3f2c2170fc924b601b81a892570cd419983a305920f02027c42b009d24a608a83f0924f015c02c853c924b086c0514923832a169a490c11512310be616082f8923f02fc04248698702086c21f8466809f21a4027491d85be22ea48dc6a705be1a3a026c025009924661d183ee922f0b0c19d8318922b113420e83270885244e0ea81fc9223090423e48e78856239a485c1291215243e097808089e30fac08d41c7838e148c27842bb857612da486c14707a200fa485c1ed00d124261e984ae920f089c15b406b825202a4035490583da01b2481c177035524060e287d691ff065413444cd841a13323e2c47504c91f063e081e90f8923f6194844291f70b1418c48f987360eda47bc8ad009521a6004800310d121ae160886a91eb149c11748f38a220b8a478c4a1113d23be26e853b035e0014025404f809e06b2473c2110359235617b808b035914ce1b1833b06320b8c2998542915f0d3c164833085a70b4c249479787d61faa06ac0d501e510f61c0843d05a60cca1f1c10907c51e0e20a842284fb09f440345a7884a166e23884aa829b0534457457986520d722bbc413084515c622b8419086510c63d687b508621ef22afc01b00ba018411b81a303f504c60d1826e8037006c2b885868037166c14381310492006c2bb88e70b4e159402e805f0abe163c02e805f00ce04243c1457780c601742bb85b9089a0bac1ae45778aca071447385a700ba017c14881090abf04dc2af401b8b36159409882490b32006c2bb857911aa16e23c4c4a3083211f22bcc06300c21134224841108fa128c2da457780c6017c1cb839b07e6169a00dc09b011e0e5400d457383da1e2200dc2870b3616ec2c78599003600341c685af05e20b7c3e54559871a1022098c28700c6017c477857911ce15cc2bb813107ea0fc2098c05d00be0f541cc840b02ba0ee4098855902461e5a477c05d00be23c447748d985be108a2cdc59b11b20a1c47987df07a603fa479c05d00be23be2ac816f0269166e477859b0ae6239c2bc88f18212208c2bb459b91de) (ReplayFast.packedGroup 6 0x67428984de93e3082c276483986ca20e2466c14111991fb61bf87ec936f130424948e7898e121c2214893815e012a0abc15701e5206e1b182c305e903be40d80ee835706ac40d80528a3302cc025421188560dcc29c851905ee0024473404f8422013a19bc3eb066d209e03881388f8319c42e580e10c351e3e48d86ca8eff0044040477b814e209a3bcc039092a0b244f84777867626da3bac007035d16460a9829a8abf0f642c841078ef2157a082c105020e13aa3b9c7c10f1d02663ba80990ee6079c3bb409983d207ac3bd40978132025c00d82ac8ef3018402f88928eeb1dd43bc81ed0efd04661f9811907d928060ea8913040202f404040dd848e037413249ff8c4e0b7c31047ed87d61fb24fec0b301621d4a4fdc59b084520de028883712d527e605c822c93ef05dc0d6c209035927d60de86e893e720dc02849f1869e0bc21a9c35310dd27be24b863501c217724a9c49513de1a6424a895293df0ed41ec86b90aee1aea2a6c0b30a99254e407869e926b05bc4e847df8066254a293c7d70562070c49a432184460c820e8c1d10535105e2938828800b07b400480050a2e139426987df033a105c16d842284f722ac22b84cc849f09ec127404f86e6013a4f6c41f0895099e121826680d3009403448d391a6076a28ac13f0a2927ae1ee811a8a4f149c1164815858a0dac17b411982aa0462167c059040e079c40a404986fa0b3c02449e78592275a4dfc32907e523d605888f5009513be01d84ef035126de1b1838e934b00ec0d449a18c9209b24cfc37f0661264619783ec864310541908424931f00ec2ff4897869a225a0e6c1d7039a0052295c0b9045e0e3c296852a8d67009c0668123015e0434359804a9317051c1e5803e92ff0dc442a497186ca0f3c42a496b86d60b140d741df819a04f4086418983be076c0c4844292bf034427844f5804e13d24a9c2c1076a0b8a48ec0bf06ea0d3404080130661242e1c6840c920b02c402548ef8b6222742d548998912130c2d9455386e605dc2a9487d887e0cca43dc109104521b61ed88948a2b02bc0b385150095219e0c6889c86430c840c681c303f92196227887c907700b44854231841608c23f0c07d10c91f7e05589048af311342bc40a9815221b22a9c42b0aa6239a2a6c02b0095000647785010a9a001c00088668f7f03cc12a826c8f4f0a8c15080a28d6f017c03183f284f303c413c46b38a0e136206dc9c101b51abe1d183a7023d036e3ee80db00451ab60f382b08c9b017c030829a8ae71efc2b987a68bff018c3264113822617fa34dc25104d91a560a9811e8d0f094444c464d8592008a01fc0cb007d078e10c81e285a30b441984325864a0d5a309c2170d661a8206dc6130222036c07b81328c93094c12a80228c470fd41f646138fba0efa305c139026e05a408f435b80fa0d6a0b6c16d12bd17fe1d583ee8beb113c3f945ed915204ca254c1c30951179608a83f2895b07b402644a9862610da23cc60d032a18ea11fc89d0cf9085e1cd898a80f3115c48e401580f20054366821707ae1ada10bc01500f21adc03c801510f61b3200ac217002a01e411f82570922220c4c8864a842f0a9411f8079042e005423c88830d2e0f4c17583bf137e1abc34344798d5a0f5c34b423f853a08fa177c3f71076208a11fc0791349085e00a83a308f101e603c8491002a263c03c821705de12a412b823f0bda098a254c2ef042e182c00a8079092207ba177c21700f2094431c82570c25085e00a85ff05de105403c82570922085c25689a10c920f4c1eb85f4842f0bbc03c825704a2085c2f383d70bc9085e00a85ff05de01e412b825108ee085c25445ff8c4601e2177c2ef082a01e412b85ff0bde1804252862312e21812311c015092211e6490811507e60fec23c45ff85de005420a80790922268223cc3c1026e0d3c49542ef802a01e412884910ade15ac4a98633124204541f983fb05de24aa03cc47900f21a541eb86230bfe25f4152864c88f301e434a83d707a6188c23c80150d3617d64dc82eb100a0efc2fa86af82060e5c3f0469b87a606540ee88ba8d2b12bc03c464990f61f7c2f5464593d2208a311c07913be188c1eb85e70c5a01e4311847913be191410bc41507ae26dc17582d70c3a085c213464580f2188c4ef86108c470a9403c89df095117963ef85e48c230f5c49986228bfb0f5c1ec86948bf30f5c1ec85f888f30a9423c801500f21924256c6450c2212b42fe4611895e25fc3574479802a01e44ef864908ef184425741ef832a098c23c899880f30a9403c41dd85ae0f0a03cc1dd13be254c03c810303dd01e61ee847712d60654300839d00f111de23b84150d361af24b5c3dd0aaa27aa0f7c9df03ba254c14d81c303de10543ce81950bde279430041ef83de182a4a9c0150c7218c41fb839d0fce0bac31041dd854a277c4b581dd022a254a0eec01503ba267a4b5c0150c66192608a81dd892a0e8c49084c303b9191624e849f0c9100564f380150c8a0a941ec86978fbe21ec3254645854a1a5c4b5864493cf00544eac29d134b181c33d88b70d9d268e4ea867a92a7267c319491d8f3a11b40f38320838f081c0e3469b80f2105441186c680f320cc4f340158d36254c34d89e1002a01e448e83d50d7a18040ca88bb076a09a248ec079054a267c48e88f9082a))) (q (q (ReplayFast.packedGroup 6 0x67e12a860b049e273c0418091023d066e32085f712021a42001c19b0006067a0f0c9e9083a07841934281821204aa08cc49104aa0462128c89d11761b420d0c565038a161a08cc11900c60cbc0d0424f84a219240f0855e81fb0a7c07e41a38f3a2274368410793120ee207ec0fd0d0e223c08381a1099208ec1958281049e068c03f82d505ce28cc3d382a105460fa418f835885ab132411d888f0342093c0d187fe849f132424b87f7049e124424782370f4e0bec16a84528fff125c229432b820e1324447823b0342107401087a70ffe118c1958a048fff0a743d387ff08c60cac51f455f891e0c9c324426b8abe16641ea85a2849f093c140826a864f0c9c42b4a3f883a112a51ec2df0d550b56173831f05a90a0e4bb86ce81fb05bc14180fc84d709ac129821c8f7f201c3df4a3b8f4a1e1c0f587ac94730ae408047bf8f7e03fa07ec26d01a603f2002c177000a06b251bc0c3072928d635483d50d7928ce245826c8c470c4c311464391da190a518c2d706910a4647682910c87190c2574291895e0f4c1484a2f80c201741004a1b85ae224228bc0490621127e1fb85168523077424f4105820a0a4250bc7d5038122c603880a285d302b44584069814e01a2000c0af000109d647482e881a709d4069410580ae0412506c223142d17fe0a085fe8d5f1abc1df4a01889e280220bc0b1082d12a646984a90fc1173e1ec85ce93bf069c13748b985520a9c45c449f895611c424e849f0846192a2f6c28702de17b2447c1a7111d190e1ec86428c1f0f64307464387ae190a1f4c37906f60fa2329c49f0936194a4c6c3d913190ff61fe888092c70f644b1458b850a277a174c58b04da0bb4174864893d309bc0d3899093bf0f6c08080ff029605ca4e0c49d093618aa46fc16d02711f3603e81368143024c05083948f97025404f81728313062422347c9807204e23c9c15b014509e6441862e84b3096413c47918212237a11ac2350472028a04ec09301391e3644a83bf074e182a19fc33f0f220cf419d878c8f231f241a08790867f1e4c3e6833f0f9526861fb840c834319244ef4169820203fc0b480f2808b01140d04385808a0e1206ec04501b9230e02288c2904301144104519808a14624c7c045131d1e9e02287a6932301144d0416d808a05b206dc04501b519260228648872301141c84983808a27020a6c045029920d60228834918b011446248b9808a22e2464c045119121c602288708a9f01142a747f1808a1fc2051c0450145008e02280228fbb01143ee45a18aaa06342d08983114525662bd88649263038440448f791f20b5c28b48f182de23be4f4852491b313243f148d388a201f41004321864211b22cdc59b11b122b61cc88f0908712442f243ab808a0eac4c880228d5b05d4456457b808a210a2b5c44f096d154e01580af11ed011e1608552808b011c0df856b008a0ae407e4047808e1ab42b5829f0af51ab647680478ad60a1c02381c1031a23ba2d8c55913760fd422a89588b57207426b8904835f0d940d7459587ba0cc22c4c6ad0fad15ae2c4827f11a616ac2b585950b62286c4dc45a180fa28322bac241126115ae2c482850aea16841cc84a5110615ac12085b1113e16aa2d0c5a111a723b42ba457d810e012a2bac575110615f22bdc80f0af516262c4804512ca03f22c5c3c1092209b22c4c58b101e16220ecc1d90535124e2278889090a123c25b84bd10c90a66249829911a524661fd891884770a1c11d4a2d86261f4a219c43308d50c6e19e831a945712c415f478583ce1e121f4c95905590b461f4837f05a128a616f834887570eac1d48022916300b409388b0944f280c1c088648d3b1a7435f83d50d5528960ea884090fb0e0443e482580ae2092219c33b0865274e3fd89d3110d06ce13b81b29447052c079432585ce0c924f9c059040e13b24dac855005627ca495c3f312320dfc495497f85ae26d249cc489098d249622a88fc823b055408e490f87020cc20d0c1a1034a008a47dc1b7030a07ea44bc1c10faa07ea437c9390bc5034e069815681bb030c06e44cf9062133a359c13d0d6520fe1b588fa90370cec40d481186ca21523e3c2850261060e0c189a48f870dd444b4795879225fa0efc12303bd0d4e05f8352870b110c2248385124918e605d886e8c5b02ec487439387d60e4a034c1e900d1086e10d843f10ed145e204881107c10886110862c899f1f8c00a4221910618e20ccc45110f103761bd8220805f1f0c3ca81e90f8d00160bb804103da00bc02a8517000a139426984cf107e03740cc415387fa054c1f840d987e20fb406c848d053a0a94453844a94430fec231895883e3019c0f8418b83b2062a10ec1c1036708740d94a1f8826236250ec123081517e62fc83d907aa180250dc2d70aed17e62fc85fa94330d941c749f193e212344df400186ca000250bc06503d215ca50ac0bb0109284e06684f4922b00dc09b48fd889a23f20f0c02103b6078410d891494230a141374a0f889e07541004a0d88a2080a505c46b102e0cec3c14a098c1a0e342fb4a0786ea0d3419a48c380c60dfc461439382aa0e4a1f2c31507c9281622784428bdb17b407e4a03889e075422449f18652215a463c44d08a200521adc45106b5088611088c690bb02d44f845ff816e217228cc0390bfd144e0bb80290a32) (ReplayFast.packedGroup 6 0x159416b83d70bca19a22b2c6d307ae19a42b2868f0bbe0e342da86d10bcb0d242a58065062a222c36245b58aca177c34782678da60f5c33485b50bca280c13385be8bcb0c4c2a54565833203f431b83d70cd2159433e45df8d9626e448d4565854a168432b443782da04ca1ebc19907ae0ff62ef88010cf90f5e0cc867d01fa18dc16dc2db05650e464b288a285b70574477419983320a7433441e187220d6a0ccc2db0bbe0664362810901fa149431b41998bce07843538199089e25b20f0c5e50bce066422781e1099221fc51083d685b7132416d85e687af179c2da816f104e1e9a0f0c3ad07ae1aec1cc83ad0aca0ee20ccc6d10d96105414f8657049207840cc86a707321aea0f0c1e108f9066636586d103321b1407e8637082a0a7c32b89e50d7506662f386cb0992066434786d30da20e8c1fe83130d1e10542f38437038626641a2818d00ca23721fec3a30da60a241f983ed07fa0fd42ac83d30d5d179e30485e5053e195c4be86ca8bcb03f431b45d58b8e038432345d387d6267a2e7c3790f25170e14f85ec8b830f4c4e24581877a17a22bcc7db0955067e2e7819e8347068c342453d8086016c1b584ec89530824481446589660d7a229c17f01fa06a2223c7830f3a0b5c0c684a886530ca416b86550aee195a194c4470b8e195419487e10bde1664229444781fa111c30a864f072e0e8c49f8646888f195c22382d70aee1952223c9bf110e05540818329089a16044e687fb0af202fc05180fd08ca185422381c303ae14f431e45bf9112123c501459b850e226a190c457064116660ca80fd0c2902ae05589f28b1713ec29b83d106e21dd4486457b8056012c2a680af0f45007600e800f035106860d085b88acf0f541fb83ff873623da1c2c37d07090f662f080e10d510f5e35380e10bbd0ef62fd80e10b79099e20e81110af6011403b8a0e825b113c133818d025a080a1aec9dd07810d66499862685db0fcc1ff428b87b21a0a12bc1e70515062e12b818a83ff018402e81fe852301dc148418583fa06140e04251889a09443f482ec84a30454128432791860d62176c3290bc90b9e26482db846e0afe14382be80eb11340ea8a0f00f601d4193805d1306164445c82550646111a114c18d04510a3e082864283230a1c11b8a1703f90046441801103220a3c40085d2851f220c339428585da0f0a114c80b1225064607e82e7020b24244fd4011853e004408283d711da192a082c6970023041414f8010820b0a7c08284af07ae248c47685ea820b0a7c07e84af07ae187414e80fd07ae179c07e83d70c2e18ac07e83d707a615dc44e82d7020a0ef431789ab03ce0a141474105913a06442bb82db006a0f641ae85990c1e159c4dd89ab0492116c22e81e704520412008c237050e0874008858a81b30fec19680d88b3317042cd85be8b1708dc14381c1112e1f5404081fd096608ea0f8c19503e1161e19584aa8a5711a4295455f892a20c2193c41d064d154e01e8552897723a446f4473836a23ea09dc13b07fd0d761ae861e85032804140800f002622441d5848f12de22221d5ca03144e0cc21aec59b0c49062e0d8818a85f70e6441e42e78956127424d862b0baa11cc34c42bf82de0afa148c00f0c150a1631481090b850a065008039141d09d60808a2301fd09be34686c3062a1b32136c66107aa198a12ac46508c6028a11fc23f0c8d094e4b086a484a30ca44df83f1091a12ec47e423f87aa193a0f0c1e10c9e128432b41e18946129435d41a78bba058c33d41a387aa1a220cfc5d107aa175a08cc2a1118103f64f087c704fa0a4407e828504de06340d1828081fb1f1c08c80fd050a0782098c2d306b903f61428131050a201c07e419b8d8605a643d86b881fb28440c6811902d20a4407e819b033e069c11f889d0da508fe44e85df133618220d3c65505ce0a020cfc669113a199a0b4c291142206340b4419b847e19ea0b4c25102d222742ee416984a22274333865511b61b0a08cc9e10f8e28440c6829102320a1413684911326066a08cc7c704fa09d408c8285052209b413789df04aa063417d8169034e0f4c12a8253033e273c1d5810307ea21342148453913a195a13ac119050a09d208cc2850d3604621f4c6a90d22234435e42fb8cc6197c33388d10cc10b5635c88a10d49094633485df0d8a236c32b41c5947a1a4a08cc285100e04620cdc19b0abe09420cdc6cd0d9e1b2c4e381c50d990466142811905f621b4148813103360b54137818d05020b7c1284281850219521acc381098d0bee08c828502620a4417d835905aa0fa40cd845305020b7c2bb866911b61b12140c6cd0cce240430341a78b3216d42c78a1f0b5d0466142828104de09b40d3811888531a342ac86ce86af121c222428185220bec14280fd02620d5c140826f031a10a22b2c6bb07aa1a9a214c4290abf22743c742fb850a0bea140c68d0cce1774361860700ce0a02229c63d0caa17bc32888e30cb10fa62de85e10bbe01e42ee43598daa1a4c35f85e30d921e44336419f91d2067a1abc67b02a719f43378a1f0ce103660a980d885230a1440382908657127424d86b4863f145c1ab41e191d20782173c84d05ce1f5a17dc3db01fa162c04887be85cf070c08189f085ab1aa42fd86611202191a127c67b044e181a0e2c667038a181a0cdc19b0cbd)) (q (ReplayFast.packedGroup 6 0xd4c4bd87b100220ed42e840a7800201543c380690f76029c3dc40ad800201543c380690f761ee448e80a7825e100c3d04069869a018c1f581550ba6281c00f8013083a047c041825510c9015602a87a101521eec0568055024a1e8202ac7b900c61e643be80a710a201543cf8127142601a4003810b0f61015602a87ed0f7502b61c9879e8153100c3dc40558efa029c026c7b901521e643be80270096135c29b830b0f721ec43ca803b860e1eca016c2ff0f65001e01687af0efa076c003803b009a07940f480c4805b06ec003c007009a1df2003c1450efa1e6402a80cb0f3603343cf8151000e1edc056802d00ca000451d88350096135c26c853709ca22cc3da837d06fe1ecc3dd81af080a0f243d080f70f7101560ed8799005a019402a800103f21ee43be803d01ae2144026833909ae13640f2881901ce03941d683b104be086c3d984ef0f4a051451d8261032a063c10984cb047a0b1c14f82990ca611f214cc9350bb9086e18181da83f30c340ed41ed840a1e4a0edc7b70f62216c3be4187832622720c0c7a102ff10143dd41458efa1e9425687ae80d31e6409380cd09ae136428284e5021a1e640938001028a1eec1bf814d119201a2092c79902461ee43be8799080e1edc0578a130f620d2c1ee86b282170f741a540698f5a01a43d740ed828613ec28284e901da042c102884881af2144053885881a718441ac40d186061ec2067c4010f71031e0bf87b8817b14f440a845d01a102ee03587ba815310043db40a58a9a0cec16188f309b1024e18787b881230abc3be80b30e660aec01c800103f20d543d288d703ee07d43d782cf0f59023e07b879a804b00f40a0836713e6136c415400180020092035c4050f6d000605d80a9011e1e8403580010f621df42bd84d70a0a02443cf80a5011e1e84048879f02461e62048c0010f6202a4047877d0af6135c2a0809301761edc04880d7023613c4092409381261e7c09080010f6202ec04787a100d602a43be857b09ae1414052c7f507ba034c08680cf0f35024e09080010f6202ec04787a100d6123c245849101521edc05280930e661df401e857b10b6136c3c380bd063601c403987af05321e5c3d687b506c627ca000c0010ef901ae09f80d30f35000604787a101521edc063879b00d61ee400083030f6500061e7800080d7023c3d080c70f3604fc01e80bb01521edc05283010f660d9403580bd0f5e20ac26d89f30f5a061c0c0805b00ae1ed43cf80d70a31060604787a106021ecc03580bd0f5e00f4063879b027e02a43db83651056136c10d40c781a602ea047c0c70f62023c04a8093118a1ebc04888710f0e1df405487b706320ce419e87b50592174c3cf8181068201320c0c0bb0126023c0f281ed03d21e943d681810076260c0ed40c7812a024c04888710f0e1df405487b7018e1e7c42d8341824e1e62063c09101260254438878701521edc1a0808f118a1ebc3be80c70ef504961ee8124818f02ec247848b0922024c39981e503d2031a092c9170f69031e14c87ac817704943dc80c70f0e02ec21e87a0818f11843d880c7011e0254012809308a61e8446287af0efa02a43db88510ef6135c27081e503da07a42a0852d0f4a1eb42ab88770f7a10bc21f881b0f691186063808f012a009404984530f4223143d7877d06330c643bd40c7811e0254012809308a61e8446287af0efa02a43db8339067a0d043da87b113ce10bc06387bd06d2082c234885109ae152423040c78672009405487b7067a1ed41688733018d114e09287b9087b02a40bfc4070f6d059e20387a0824b114c012806b0b81031e21e89b680d71e1c3be80a902ba05fc06384e70a1e088c05487b7014a1fd4035833d0f6a0fac3cf8125027a0ac40b34453804a0c2418d830d0f610c6e05e87af0efa02a43db87b3014a00ac02584e109b614b418d846901a10c6e05487b701761e8405e87af06ca010c05287770f6a0e4c3cf8057027a086e42e80d1898a1ef2012c0a90f6e1eec20087b9004a02ae18487b2804b0244049809501521edc3dd84050f4221c43c3877d004a03043d780d10f6a086c1c680ab0f7a082c47a87b706821ec43d7831983ca07b40f487a50f5a00ec229421b81a21ed40488093012a02a43db84050f4221c43c380c10f5e0d9c18c81e503da07a43d287ad043621dc3de842f041611a42a885310a8d0c660488093012a02a43db84050f4221c43c3877b0ef9034605487b7080a1e8406087af0122024c04a88710f0e1df41b382c5067a034418d84e709c614e42a0896b07ee0c62068c0a90f6e0cf404981e503da07a43d287ad10ee10bc17a817f0a8502ae06087af0efa02a43db8367012a0ce41a085650f621eb41648333085e02ac0bf8520815707a41038043039222ac0ba87a5131e05fc0558145028e1e7c068879a8acb0ce41a0887d05921ec20bfc4db10a102a605f87870efa02a442840c588a61eb2054c4d909ca135c282877d01861e8405f8787018a1ebc0498799025220ec05480690f4a07943d688c102fe0a2445288450f3d01ae035879887fb04dc0e1896887af0454249425184a20052133c93d0c7506660cc83fd04ce066433e86d3116e1822133c6cb0aca099c4ae86d084cf099c03e819907ae19a433e81d510162102133c5b50da21a3c2b282d704cd16d6369868f071a) (ReplayFast.packedGroup 6 0x243da88370f65000600887a10026052c3d98001000e003c3dc83c90f7605cc00b87b70fde0a7c00887a10296002406a88a907e5005e3d9800f0f72004c00887a10efa1e64013814b078e0f3400487b5058a010c02d80b300960f5426b84d90a6e206440a801701e60324265802d01d1005e3d9800f0f72004c00887a1000e1df43cc80270166012c26b84d909ca15041e487bb006e1ec4000814b02e61ccc07880170f0e18e41aa87f2802f00443d0801302961ecc00487b50f320ba419e879f13d620fa007c0110f4203dc009400780221e8400980f70efa04843d987b907921eec00b800f04ea003400887a10f66001c02687870f6e00e401b87b0802f1ecc00887a10026052c004803f01aa03cc45483bf002e007c064899107e61ee41e487bb078e0f343be8799004e00243da82c5008600443d0805b007500fe00887a100261ecc3dc83c90f761df43cc8027024200243da82c50086016c078803f000e1e1c02e812f0f3e033402687b7062202cc165804b0d5a008a003c0110f4200243da87b3058a0dac000800710a20de43f784d7029a0f74262854108620c7201fc7b30f720f243dd812100221e8401f8787000e1fbc35b804d8556153a01fc3bf100e00443d087b30f720f243dd83c7079a1df43cc802700121ed4162804300b604bc3cf83f3019a00ee3f787b701a602cc02584d70a6e132c40a802d8836091423e40138f361ecc00487b50f321df40138013007625aa009c77d00261e6c3d983d1079e1eec3dc80110f42053c3cc802700121ed43d982c506d60c3c3db80b30096135c27085370a8214b440a883f05ea00b41c7403780221e840a780090f6a0dac2a680b309ae138443585410a5a206c48b8777005b115c1ee89e30f79004e3cc879b019600243da87b306d6000419c80130f6e00b43d880370f760de41ca403b8a7614fc28084e10afa00fa016c30d01fd004e19c80090f6a00443d08001067a0cec3c387b1007218e446b862d02421e7c00980b30ef9004e0a1879901961ecc00887a100121ed400984fd09fe141c29e810d040a0f7c3dd814f10e20e1c3de820b041e1ebc0f987ac8027050c3cc80cb00121ed43d9836b008600443d0805b121a1eec0a7877d004e012c04880ed09ad0046008806b0022050400487b50f3200b43d880330076004c182877d0f6602bc02584db0a79004e00987b8807700ec00883070f660f24049403b81121df43cc802d0f6200cc00487b500220db402584d70a6e21543d98305015100b601d879f00be00b40a8877d00121ed4008836d0f32000401e8027015e012c26b85370a82233410280a306f60ddc3de87b3058a25ac40a83f708be0c72016c0110f321e6c3be8027015e012c26b858b005900ee00880090f6a1e641ef807e8027100c008c01102ba0402008c7bb061a0c3c3d880090f6a0c243d982c506d61edc05b833b0efa153443584d709c2136c29b85410a5a245c17a8a1907ba115c3de8387027602f2004c0090f0e00ec3d087990252004c003400980221ecc1848008802300ec3d0804d069a1edc19c879900221ec4041879f00ae033409e8123010a020402a8063000207b2042c3650582010c05b803309d213b427584f30a5e14e407282e5030e20e2041c393010301341a687b70076060202ac04d069a1edc01d87a106fe05fa026c04d00761e843cc80550f661fac3cb83dd0f3e01fe359877c80ab1df400987b700221ec402683f500761e843cc83130a9a135c29b850510220e4c3cf80cd027a048c3e8810c809b00ec3d08013017500ee004830f00121edc0558009011e0d94004803b00221ec43be854d09ae13ec26d80b3007a000448687bb0726230c3cf820500ae050c276403b8f32032c0474037921a0f44281853f10a9004e187800880230c34004c0090f7601543c38001019e1edc1ba834d072900263cc80090f3e033402a87870f7200043998011069a0d3c1a887b70f62004c03e877d016613d409187a111861fcc04e401380aa1e1c008834f0f6200043cc80090f3e033419c834d0f6e004c03f81210f72212c27b84dd0a9a1df2009c7990f72004c3be854d09b214443ef83830f6500461bf879900121e7c06680550f0e1ee400080110f6200dc04280830242004c3be884b14260cc4279808707ba214a01bc79900221ec4019837f00121e7c066805700aa1e1c00081e5009a004c01b833113ae1df43d283dd085e00f435987a1118608140e787ad02f2072429084db09a21534160803b0f6d013600887b106fe1e64004879f019a01543c387b900020204090884b09e61414026833507ba043404384f50ef9013639984bf0ad5004616880550f0e00e416483bf05e1002602a878700c6000400887b7009a1eec1bf815501460814004812109e2003c040807f067207943f882150f7a1ebc1b4852a801300443db87b900aa1e1c02687bb06fe0fac45787b10f320ed401981550002018c05180a70f36032c42584f309f2146c29b853512e21ecc3f5833706720b8c00480ad023a04bc0b340ad885e081414481d703961eb2053c0550f0e01343dd895f025e1e8400880c680d309544ac404d8022033c3db401180aa1e1c000873306ea0d3403487bb00220484040891f0efa013400980b1015e0ccc3d787a1089e0af40a44011815a225400080550f0e0d343dc8799014e)))) (q (q (ReplayFast.packedGroup 6 0x1fa02dc6ab020e002c06c86d5015a00440cc82410f120e6435f4011820e002c1ee80ad00b6129c323801103321064253864f073212640478899107a18f2005c05b094e002c32386410caa129c4bb864e801704340568241020e016c05a83990482066424c811d023e0a0c1cc824107ba23442d48667076e2024207847d05c20b6406f841b0016142c0ef884c823f227c346411d9132047449885cc823b23444a185dc816b1a94342805b033202b4355838d0826164c24c846b08ba116c44f840f0ab210942bb89ab07420e7c1fc8035032602d4076410d820e016c34f811d0d7e1a2424485590c46152a083c05b0c26041c086869f076e047634482df0d710436083861300b6129c08686470c820edc16f8654821b12640cc80ad0c26253c018810700b60fdc2144107815a0664253810d024a041c30988470c9d041e0cc810d024a02b402d84a7023e191c32883f7023a041c121863d0c8e175446383fe823b066408681250c260472092c41308321b3208fc0ad0c26090408ec49908f9043630980ad0332129c24c810d0c8e090444f86a4821b184c0568199094e1264086864f129e1ae208cc4c90b350436018844d0acd02b60cc80fd0c62189c021863511a2188405685e900f2088422680d90ace18ca06cc487091223f42608886816f0fdc45e8a1d101102b60cc80fd0c6218d446886210ade129c30a8499016e1144190889d0442063405640b78c3209241cc889e81431af41ec88a08023004432c408f8c9e24c42e3405b811e025c02d85f903321a7412980fd01a6129c11f824104d6028407f869f113a06340cb807f000e113c056852704d902b6243848b122607542c88a270469028604b8253033215dc04b825301fa034c253823f0482066424c83af113d023e04b805b0bf2094c07e80d3094e08fc120819907a612642648287046e023c2cd823b053a067c0ae826d0142038444e812d031a06140e0821d08a21dfc23940a188261a742c9869f113a11f42bb8193032e0e841e2839f1216008a02dc09704a603f402d80d2812f129c321402f8516068a00dc287014e05c40b5801b08aa09542dd89bb0b1d006e05080a702de06640b8802f012e06340dd829d003607fc3d380d9113a17740cd866680370a740b8829f0036132415087a7031223041ab8326812f0a7c05382af0322025c3068a090f021f3c3d5846f08ba105a04bc16f142a0a7c14e88bf021a0702024c667032a1862017c16f089e2854053829f014206640b8815d05420a7445f80970f4e036401880ad009210ec08c80b70ee600bc0da842b0001046650489a10c0102b614f80a701fa02b40e0821d0fca27b2056c8c1089612340c183c1067e02b2050c17102d613240508a3706f20c3c410829f06f6131c51c88e7053a121c227844b0faa04640e0410d8fca02de2b980b70f0a1e2a085c2cd0261041625082fa815b02b431040ff8ce2029e255832b014e12bc255849b093a11d4238826507a6108c16b83b507861a62011c0230ff903de011855281e3008c2ff40ed804613aa074c0231025039601188ce8017008c00540d78046132a046c0230119035601184e8818f008c27640c58046134205ec02309a902ee30088b70d7d00c601886c911061ac2018c031018a12bc08285fc806302f40638031053a1992018c0bb01aa1b1c121851f04ca00c414f86510d86033c0cc40d5889e1b0c14e866501aa1a2c1c6851f031a25140328a2912da1a8206ac4c90abe1a84121851f11ca063400785d8818f02f405d80c701a303440c6844f0cee0354035866481ab1b0c0cc80750d1615dc50f82d713721a82063c0bd0176031c068c51f0cca15541528650818f1b1c06881c3018d0346361818d0d8e10540cc857708ae11b4219822305fa1a2a067c57708ae15c43c4846b076614ca05ec0bb017a181402d86c2817b02ec05e89230189031e4e38198818b203c36040bd901e180a05dc0fd08ee18ca05bc573141a07ac3d440ad8b9a1a144ab865e81571a7422b800680b726a40cc4059845224ea011c0230956126c2ce40238046163402c88750ab9016602c857f015a0a942c24059815602dc2b1805b00b202ec2db88730b5902ee493858504820f5c2d685a50b3a128c44f8577072e0e6c16b83c10b2d02de4be85ac8167222412e82a900d102b649380ab81fa15b2011c0fd0ada0a744938584804312341d383a3074a00841d582910045015e02b88908153248c053c0fd138212aa052c5cd02c619ba010c021089e107c052409380c2024a052c1d301250276011898303a1024e222890f0891024638084b6811f05bc08040898112258c044898d01fa034c3c1888309561f1424d83b50d3102260828586810f03f40214085881a10240ae83d302720f0c0328a3081071494091881e802704540094081840e05e445a407f88ae1e242bb881708d60e641ce853280d70ac428f8223031a251c0fe4057874623842d9811500aa0b244eb8493100901564468250809b107c0c5404384f218ea01fc0290b5612a201dc86700e900de0ca8984805b21bc15b8680802f005c2f7401f8baa185200bc5990ca9004e421829a80230ca4328400f80fa0ff44694009816222ac014882c800f263451a4001800203443cc80070f720ed43be80090f6a000401380a5060e1eda003c30900031df43cc80270002) (q (ReplayFast.packedGroup 6 0x1b64002803301f61ba2002c023000a1bac24a86f3076a010605386aa80670014375802b0de200cc19d86ef0a2e0014011802b0de2022c37180410162082436f84050dea00cc375833b0dde125c02180b9092a0c24376839306ca1b74099813d127a02b405480bc8067008c36f849500661bb4184869d0de500ce011802b0de2022c37180b1080a1bd405c8a190a8a084426286f6804702c401586f108d21bdc01186df080a02fa011c0050dd61b64019802b0de201e4377833b0586022c37180410dd206f407d80f50dc21bcc36d8177076a032c011407f814e27fa03cc00513ea01fc00c808b03821b8c058802b0de211a437b88690dca05f43758209008202e403c830901f603e437686d90dbe1b6c1b282c10196025a03cc079005612d4002831e80f300ac0028517016200ac37884690dee21a437289f50dc2079c00c808b038212d40fe80050dd61b8c02083d306121bb4504880d012101a61c080630f4d00164fa808b00320c0c00280790dda0c3437981c1092a12d4034877910d2026410185f880d309fc379806912a61b62034c6f309060f3c1e486db0dea22a40ac838705d9001604583030dda1b8c3708177016206b4002851d0dae14fc03440bf898a1bd2058c0190dfe029c0588497092a00643a6828705621f0205ac49513de1a92058c02b00321d4c37389fd00321d34090802700a6136440c80b10e0a032c07380b30eaa03ec38982b10a2902ce1ea89528163006407c80f50eaa101c38940af892a190a056c495092e010c35180e10bb5024616b86f101720bcc1b28839062214e407c80fb13e61b6c09f86de811700ac04581b90eb9022e0dc81b5003200ac06089fd01161f54056874d0e421d0404888290012081c3b184d709be10bc10f851b0a52119c04089f9013e20ba056c019036a030401589fd01161f54390874d03ce1d02045c0a70115028624b80a08117066439080190e9a06c424b808b053e02b411380a1814219ea056c0190e9a11a43b187211052135c2a084fb005202b426280af0ec20d9c07440af8366131438381470ec102b600c874d08d21d8c24a84970906081c11287410be603fc30d81b3054a1314434870703c619743b083ed0eb610bc068881f1316206c47c408b905213842968029092a125c02186ab0d9e065447a808b143e0e3a055c6cf092a12d424b89a5125a1d5c1af81c4812300a424b84690086082c47a8089832a029c36740698ef220543774051876a207a023c72d098a1caa015c30f08fe12c4015837b06f2131a015c0d900560144394830b060e1d9402380690e75011e01480190eaa241426b85370ed20b0426d80b1007a082401f804701ca09c43b780c9098a1db41b88157018e2154075870880a303640158091060e0c2c03f8089015602b40288019096a07f429b881d015e02cc24a89f70e5e079c2fc40af8e3a133438f40ab817e135c29b881d0156006405780b38ea21cc43a782c1016502be4fb80b50e6a0b043ca82f70e7a0dcc262873e811300ac06c8091060e0c2c03f8089037202b405f84d70a6e1c5405787590eae21ac3ca837301871d842628762817f006444989050e2502b6061814c81130224028c4d700a102261858537015602243a187450f2a0b043a482f706e613143a540ab8e4a1c8c160879505ee1cac1b984c50e59022629b803d003205e404487510e9e0b0417c80d7079e0324382827702ad0226004842f01120662048c30701b200ac00c8481092a12d424b830b00fe0374135809101a6014426b8537135217e410181fd017e1f0c10c85cf088602ac05640dd88aa0e2424a846b0d39036637983070dda036426280a70dea0f242d180dd08061b7a06cc307019a030403c40cd814e0662060c1b90dd102d600c875113ee1cda059c17711a902b63b5876f0ece1e543b840a1832a186a03fc07f0dd600d4370402b837a00ac1858756809f0824077890480571ba401581b500020c1c00c874d01621d8c027875880570064183874d0dd21d640158905061e135c3af85370f2a13143b04097827e03b203fc02b00521c8a00cc4b500fe00640dd8a2e803306fc03f8061096a12040318449090a193402e800d0032125c0d487410df21c840d081eb101e1582048c96304a501fe0dd81b7037e025c080830d06120c3c03f80910e2a000437487210eae1d643ae81770582011c1b289b501ee1d8c06484c501e61d841e88706812311fc25884b5090609c412c871500021ba439087570eb202bc0bb885f0582011c048820d01ee1d8c3a080cd098a21a438583ed052e1a5204bc1bf0dd206ec390802900a2136426981b7000205dc15c80c102ba088c23f84b1092a029c4648215013e218419381e50f9606740f082b502a5023e1e5827280ff056c38a8761080a1d7203cc6e30dda10ac37b4077822a0e8c495407180e2029c354407181fa088405380a080d306e43af405b84b60762008c1d5089e016c1008a250472069400885bf00c602ca008c1d5089e016c10081a5144a08e402f801080b70174038807701660046088810f00d1002e04b80ad020e002c06c801100fe016c36686b90aea066202dc07f00b60044083800b01b202b40cc849900f2254435e40798332104c1208499129e01e41cc860111ca111c2eb407f80b602b40088241020e002c06c81990d3e1aa4352889d032e) (ReplayFast.packedGroup 6 0x37605385f681b3029c31040d7814e1a2206ac0a70cdd03460538692819f029c2e640cb814e178a064c0a70b79031e053861a8187029c30c40c1814e185205fc0a70c4d02f6053863e8173029c32340b5814e17ea059c0a70c1902c605385f2815f029c32f40ad814e17c2055c0a70cd902a6053863c8143029c3304099814e160a04bc0a70bdd024e053865a8123029c2e5408b814e1722040c0a70c0101e605385e880e3029c2e24069814e175a02bc0a70b8d014e05385d0800f029c07e8221000e178403880530cfe13242dc829f0cb2090411d82a1053a0a8c051866b051a040c08489190061015605382411302009a029c0a71282001e05385c30cfe03f4110805300d2045409980a70daa057402b8055000e103c3484069814e009c05386d500d20074348838d006201e435e83f7010901e60538069003a0fa2034c0a70062005436a80fd0442132433f82a50cb216843488069020604dc099806502ba0d141ef890a80d3208c35e4053814e0b6c3354051822600c2025c3a3006100861d183a5091a113c0498020808f2244018403f87da00c201ec2250561009e01f868d0096009c090807900621ae41ce83f70fce1b3401e866700d2014c1774027804e011a027c86d0061012e07e86350d4a012c4bc85dc809700fc03c80310096199c01e8090809700fc34686a501fa18d4367838d0a4a040c099813702ba01942078051069100fe013803f00f2011e0d38027056619ea01fc0270cf600fc0258391008d012e07e86350bba0bac025403f8062199c01f81690bb900fe33380fd0c6a00cc01f4027809e009c01fc2eb007d013e2e185dd053a199c027808a804f0a7407e86350cce090c0138079004617740278080804f00c42648003004e0246137899c8117170c2ee808b053a199a045c0fd0c6a255c352404b80961a92044c1030139020647286a480f303f431a80890cce020403c40899346020617380690cce04540b7813280f30b6c33d40698b86181c33d806904fa18d4121851f04ae0ac2034c67b0caa03f431a85890a3d014e2ee83d30b5e0a2419c8895077e0f0c3c6802105ae01941378346809f1b3c346819b009e0c4c440889507ea0f4c2ac404f9436152a01fc60701fa18d4367804f0bba011c33388f10cf6241c0ae8047007e199a027c6a501fa18d4025c0e105a9011e01e8014807f04cc07e86350206149201ec01113a900ce28f818d001d00ae0538674800300040854029800215aa013c0010be9009600082d28047000446c401d8002133a00cc0010fe5002600084b6800b25fc44f40038fc60006001896500560004143849501fe000c07d8005003227f402984df0a5202c40458009004608b410486fd01661cea004c497014e19ec4ad861a8007001400c802b13fa014c26f852900020a1c13f80b101160024001801d004608b410486fc8047029c05040038032022c0128009005600144fe805309b2134c26b8023007a02c4113803300061ce401f88eb1195000e05880230056001400c89fd00a600f426b822500060e2c0af80d48007006404580250056000413f80b1004600144fe805309b2134c004803d09ae00cc0148003051e06643888027007d000e1138003033a05ec1324033844a1c3c393846901e2011a012c1bd0001007624b80af0c36259c31f4009800206f40158005003227f402984d70a820004143827f004602c4045801d015e066400487110e1e00fc012824f004f00ac01180b10946022c388820908d2001400c89fd00a6135c29b8001007a104c2bb842d05ae0bcc1b288110622035407c80eb0e050096234871b0e1e006425a81e503fa144c0e18869082610d438b881b0845002624a864308d200644fe805309b2134c26b803d092a125c0cc80090f8202d400f8227044a16040788019096a07f410c88a70386128c2098495090610d403881d5055a056c395873d07de232c3098910801300644fe805309ae04cc453846900121cfc39784c5004a1cf2004c019096a07f40cc84690a3600f410480f10066011c01f8495004e12d400481e70102144c2fd85f9141209241ff80ce80671d2c2628748803b00640458005005627f402984d909a6135c40e85050a360004143827f004602c439c87190e4e029c00e8133114e1d1c13d846a803b1c9c00c8495096a125c3e082270b02232c0fe88a70e1a01ac42240018046006401580050162022c0e0801913fa00f425884970906014c26b84df0a5200cc1578a2b04760afc0b5875d000211a41048763045a131403481e50ec20fb400e836702362094385403389be14a40c6801913fa00cc24b8001041208b4025804f101e186a027c579139619ea025c1990b4e19e2019c03d12ca089426b875d0e2a11a407880c280470064015800513fa02c404580230096082402984df0a5208bc0f284970065012e00c89fd0e721c4402580270df9012e02584df0a52101439e84c50e7e082c1b4823102be03a2011c15d003200ac00289fd0162022c011804f00f2012c26f8529056608ca03cc02700521bea027c49703ca013c019c0a70d9e11e4019404f892e010c044871c804706f40114033892e010c367803300f225f40274079804e23fa019c89d0d9d008e24b8043003200ac00289fd0162022c0e080010412014c26f8529045e079405386cf015605d44be81aa800b))) (q (q (ReplayFast.packedGroup 6 0x14607e8013009b013445088eb01e1013647580b8808b001c07e8013054a03da00dc03902750016002804500360462022c045015e02ac07480ef071a0fdc41189a1029a040c0ae81330115012e50f80cc808b009c00280af019a0114050804b132e15da022c8d101dd0016227800501fa0a94009802712b6063448982810446052402288eb13560392022c9ab007100ee12f88eb1336042201cc0e701c2033a018c027139602ca012c0790512051a00fc0bf01a625d4013401d87ea067c204401580ae007c033894c80230fdc0a6400d800a000400a8011001a007403b803b02660a9c005802500f605b2012c4b30872027a00ec001053a00540088019003a00940ae895507a60a12012c4b3001a04cc09c8103021e00e40378803078209541fa8938803b000414e8009003200740ae8644803b25544d0869d071a00ba008c011031a04a40134011802223a412d8024802300440138001053a03f400a801d0076033402f864d004a016c0268103139601140188116804b000414e80fd019a00240088027003a1f7402f8025113a26b4098402583de010a00ec0fd0002009c06684130012007408e810d084d007614e80cd0012009c00889a9018e26b406c4019817600aa00bc0fd018d00460008005118e037400a8027021612cc0598011016a002c16f82a7002e118c26380810bf2276c03d4017939212ea008c001000a231c06e8015021600ec04283f70101002600e84b3000b000400a800500ee00240088089054e018c21b4011897e027a002c019000200540128313000a041c152805d019a03f422180270822017c028889d002e252c008807880bf02c44d480c6804b00940008005020e00541f381030536123c222805d897a0022012c0fd000a000408383e107ce040c012829d019a0a9400a8009097a110c2088051017a211c0634051804e0334022889d0062005c4238078808b024c021811d0aa900c648384050fb10096002800b053a0a943ea8001002a0734030844105520a4c0128045139e245401840458646028c039816d026900c62ca812b012a026c43089cf13ba07044ec8310800b000415280cd0062011404b82410946009c0028576808b000c018403b91d201dc02580b700b60d7403f80da806325b407e80c7054a0304000807910f203ac25f80a7073a0fdc008c0cd094603f4021822701f6009c44f8577113a0f8415b89af049a092c161803506de05940af845d01d9000e4e5802680030a94008845100fa000c25c803100be044414b8295000100c63e68011807604cc01883f5004e004420a80fd0026040c03b815307ca035a01dc04500620aa414e801101fa004c01381e5051201444318077007501461b0814100f500ee47482a709860aa4008842f004e218c01d88c5009602dc4eb8025052626540fd404580620fd415482a7002203f400980f700ee01ec01d813502ba05b4135840a807701744584031802203f4009804501ee01dc018809f00a200ec0318973013903de013841502a603cc06b80f505be270a022c29d004e004420a80fd0026079414480a7008a054c01580f301ee03c406b82b10456155418a82b3102e05e40af8459038d050620a804502a600ac07980f701e2035c158838d04561554159808502f205040e34153873a26f441980e4808b1054439831501ca279406b40118022001a000c8d30002011204fc0770201026e04f809501360e12033c09700ce03920a8c8eb0125053e3e980f28293088c11b802c825b012c1df412b86ea1652038c80100e1045e40180ea822b01c40638163025900c61f7803082030fc401840b787e600c2044c32d006101fe197803080f70fec0184077822a00c201dc3a90061004e009803b05d6008c03b8071017e000c0638451020203ac0698399125e25241db838907ea0b5c192811708ca019403d8089025501de009888d007700c401d80bf002603ac06983f7016e01c42048389145a0d6a01dc2eb002700ec00380d9002600c418a81488027004c01380d9008601dc03f854a80ef0a7406c804300760e8c03b80c700e2269c442854a8027010c06c803b000e0c4c18a8031029e034c14e80c7134e01c44948013097e00240fa888a829f036401d8007062a00c4189804311c22204038829d07ea031c0a6c163121500ee0a5803b08aa03644dd80428297033403a8867004d00ee0668865004e123401d857705ae0f0403f4147828e010c0a5803110da03ac06980bf0ff20b5c3fd89d307121234492846a8297033401382eb028e11342bb82d7017e0e6c07580d3093d05263e980ea828f030c0038147053e24040604147808622dc06341458fb203220a1c027019a115c505413f84be2004084413d8ae2033209dc8eb01c904de0648163016102a61218241015104c606c819501b904be07f880100a5029605282b301a904b615980c68253227406640a7924200c2013c0a7004d012605380488177029c05d401f814e007a052c0a70149005e0538016805b029c0164127814e1602092c0a70ba9047e0538266823b029c23c411b814e0ef2089c0a71279043605381c48217029c5044109814e1f02083c0a7042d0406053856e81f7029c2b440f9814e156a07bc0a70b3d03d6053869e81e7029c35f40f1814e193a077c0a70cc503ae053863081d3029c32e40e7814e1a12072c0a70c81) (ReplayFast.packedGroup 5 0xee40cf8801001703f4002810901fe228401540098456058415b400580020024002800b01d20e4445b80ac801703f400580c7072203f4012400b8a3e0634006800f001602d2006c0330486002c0138081115a0332005c195004d001607e800100860024055803301fa010c28f80fd023a009a000c00100320032000c021003200740058053000a000400d801f0486004414f80b9094a213440f8123011e242a010c019003a002c02980050002006c00f8083081d002e00280190036007400f800b00220f542d8401f81ce00bc01c8808803b170c008401b800203f400c801101ea03ac4ab85c300d1006600c80d701e60044264801b0052050c003401b8022006407e80eb01020a7c02a80f080330044264801912da05bc4c3801b008e1f240fb82be80370064008816f0c890066027839d07ee000400883e30196033c2ac890b07a605744e840118022005600a82d713710056013857701990046008801501ce00bc3fc80d6802b009c00880e7001a000412182650766147c210847d019a128406b4011802200141c68001002a03d441189db10f6268408189b1033d005602580268023004407f802b11a2009a008c015025e0054000800d04860014008884f03860acc0b1816502be03e4132851f007a0ac445b80e301be077c0c681790446046c284850d0a1607ec0628523011a01940e48317068900560028001002a0fd4485815d11de003200ac0050022040c080831313660d12008c0010a4a003607e80d9017e007c1cc80ea800b0344002804101e61a744bb8026800b013c07e804300020344079814f10f60c54065800700620bbc1e9869d00420efa000c005053a0a940008011009d000607e8001000a003401f801b0032005405e4019800a003407e803f000223ac08f812702120e3401d8144802300640088001000a0074064829d116e024200ec00d000900660088005001a032a008c01d0002048401f8019008a00b402480b101ba00440404049844e00ac4d08823004e048c47f402d805a042a022c001006100b61c6822701a9006600e8001024200b400c838d008a042a00cc121003a00b4090801d000200fc00c80dd008b266c06a4019824200644d0802703e204da01fc0fd0229007614e8005815e000405680fd01860014054804904c50016055838d053e1f640744001800a00040578007028602aa000c29d0001004e47580bc8003004c0038001003a0e341ed812d03ba0d0a00ec3db025a0c540a7400180020292009c2a5000203f40098007008a006c00e8313009a000407e813d023d007600080fd0026014408f813f024a0e3400e803f002609041cb87890199)) (q (ReplayFast.packedGroup 3 0x202003c5c3000b001c0438005000e044c40f80ab054a0542003c00b04be00140038109103e03a41528012800f00140048007116e0322003c001000e052c00480050002002c003844d00d6022a004c00700020ce4005800d01c20eec40f826911ca24dc01a8247048a0024013803705ba17e402c8099018a139c036894c801b001c0028053001a003c0c6800100ea266c05a400f801a002c2aa82a501710036005800500a6028404182b28017005c07e800500e1001e005800501fa01c4003800d082a009a006c005025e003423d839904ca00140708068801b001400680e100d220cc09282a501160414066400d800a) (ReplayFast.packedGroup 1 0x2a001400180fd0002009400380c2800b00140118000800f0a740024003800a00040118003000e097c05a81271142)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15755 : (runProg 6 (evenMask 217) (s15755,get4 s15755 0) p15755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h95 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15755 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1127 u94 94),(R u48 Z2459 48),(R (R Z5283 u107 107) u124 124)⟩,⟨Z295,(R u84 Z1431 84),(R u121 Z2951 121),(R (R Z5650 u120 120) u124 124)⟩,⟨(R u76 (R (R Z598 u68 68) u74 74) 76),(R u100 Z1846 100),Z3427,(R (R Z6130 u28 28) u74 74)⟩,⟨(R u65 Z845 65),(R u71 Z2019 71),(R Z4364 u124 124),(R (R Z6843 u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z33 65),(R u95 (R u71 Z1175 71) 95),Z2570,(R Z5371 u124 124)⟩,⟨(R u71 Z332 71),(R u127 (R u95 Z1588 95) 127),(R u57 Z3032 57),(R Z5766 u124 124)⟩,⟨Z652,Z1899,Z3521,(R Z6362 u28 28)⟩,⟨(R u84 Z891 84),(R u57 Z2099 57),(R (R Z4614 u107 107) u124 124),(R Z7413 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1239 57),Z2764,(R Z5462 u124 124)⟩,⟨(R u71 Z368 71),(R u1 Z1663 1),(R u127 Z3254 127),(R (R Z5823 u114 114) u115 115)⟩,⟨(R u7 Z714 7),Z1937,Z3661,(R Z6454 u28 28)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z2187 u74 74) u110 110),Z4942,(R Z7645 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1296,(R Z2849 u63 63),(R Z5549 u124 124)⟩,⟨Z459,Z1730,Z3359,(R Z5974 u68 68)⟩,⟨Z772,Z1977,(R Z4236 u115 115),(R Z6558 u28 28)⟩,⟨Z1074,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5052 u124 124),Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u7 Z1135 7),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R Z5305 u115 115) u124 124)⟩,⟨(R u7 Z305 7),Z1447,(R u121 Z2956 121),(R (R Z5723 u107 107) u124 124)⟩,⟨Z609,(R u116 (R u100 Z1852 100) 116),Z3445,Z6218⟩,⟨(R u65 Z856 65),Z2030,(R Z4450 u115 115),(R Z6972 u28 28)⟩⟩,⟨⟨(R u1 Z38 1),Z1198,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z5382 u107 107)⟩,⟨(R u7 Z336 7),(R u127 (R u95 Z1595 95) 127),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5784 u124 124)⟩,⟨Z663,Z1905,Z3550,Z6386⟩,⟨(R Z915 u114 114),(R u121 Z2126 121),(R (R Z4685 u114 114) u124 124),(R Z7512 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1248 57),(R Z2770 u125 125),(R Z5473 u107 107)⟩,⟨Z387,(R u65 Z1692 65),(R u127 (R u126 Z3294 126) 127),(R (R Z5835 u120 120) u124 124)⟩,⟨(R u71 Z733 71),(R (R (R Z1950 u46 46) u54 54) u166 166),Z3696,Z6482⟩,⟨Z1046,Z2194,(R Z4977 u124 124),(R Z7742 u28 28)⟩⟩,⟨⟨Z268,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2888,(R (R Z5579 u115 115) u124 124)⟩,⟨(R Z464 u12 12),(R u100 Z1740 100),Z3382,(R (R Z5990 u28 28) u68 68)⟩,⟨(R u76 Z785 76),(R u7 Z1987 7),(R Z4305 u124 124),Z6638⟩,⟨Z1079,Z2332,(R Z5206 u124 124),Z1079⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1148 7),Z2507,(R Z5318 u107 107)⟩,⟨(R u71 Z320 71),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2963 121),(R Z5748 u124 124)⟩,⟨Z631,(R u100 (R Z1866 u68 68) 100),Z3489,Z6298⟩,⟨Z871,(R u100 Z2057 100),(R Z4556 u107 107),(R Z6995 u28 28)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1207 u20 20),Z2735,(R (R Z5388 u107 107) u124 124)⟩,⟨(R u7 Z340 7),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u126 Z3200 126),(R (R Z5793 u107 107) u120 120)⟩,⟨(R (R Z699 u74 74) u94 94),Z1919,Z3633,Z6406⟩,⟨(R u84 Z945 84),Z2140,(R (R Z4702 u115 115) u124 124),(R Z7589 u28 28)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u121 Z1268 121),(R u126 Z2818 126),(R Z5486 u124 124)⟩,⟨(R u65 Z424 65),(R u65 Z1703 65),Z3321,(R (R Z5864 u115 115) u124 124)⟩,⟨(R u71 Z742 71),Z1960,Z3824,Z6506⟩,⟨Z1054,Z2207,(R Z5019 u124 124),Z1054⟩⟩,⟨⟨Z287,Z1341,(R u57 Z2939 57),(R Z5615 u124 124)⟩,⟨(R u76 Z522 76),(R Z1763 u114 114),Z3388,(R Z6010 u68 68)⟩,⟨(R u76 Z801 76),(R u7 Z1995 7),Z4316,Z6706⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z2345 u110 110) u125 125),(R Z5233 u124 124),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 (R u71 Z1169 71) 95),(R u57 Z2518 57),(R Z5338 u124 124)⟩,⟨(R u71 Z325 71),Z1490,Z3018,(R (R Z5756 u107 107) u115 115)⟩,⟨Z646,Z1893,Z3501,Z6330⟩,⟨(R Z885 u20 20),(R u57 Z2086 57),(R Z4584 u124 124),(R (R Z7097 u28 28) u74 74)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1220 84),Z2748,(R Z5413 u124 124)⟩,⟨(R u7 Z344 7),(R u95 Z1640 95),(R u127 (R u95 Z3244 95) 127),(R (R (R Z5805 u107 107) u114 114) u124 124)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1924,Z3645,Z6430⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4716 u124 124),(R Z7593 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 Z1277 121),Z2828,(R Z5504 u124 124)⟩,⟨(R u65 Z431 65),Z1717,Z3352,(R (R Z5958 u68 68) u74 74)⟩,⟨(R u71 Z749 71),(R Z1972 u110 110),Z4064,(R Z6542 u28 28)⟩,⟨Z1067,(R u48 Z2254 48),(R Z5034 u124 124),Z1067⟩⟩,⟨⟨Z291,Z1391,(R u57 Z2946 57),(R (R Z5638 u114 114) u115 115)⟩,⟨(R u76 Z582 76),(R Z1789 u36 36),Z3420,(R Z6062 u28 28)⟩,⟨(R u1 Z817 1),(R u71 Z2012 71),Z4340,(R Z6794 u68 68)⟩,⟨Z1121,(R u48 Z2408 48),(R Z5268 u107 107),Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1128 u94 94),(R u48 Z2461 48),(R Z5287 u115 115)⟩,⟨Z296,(R u76 Z1432 76),(R u121 Z2952 121),(R Z5708 u107 107)⟩,⟨Z599,(R u116 (R u100 Z1847 100) 116),Z3430,Z6174⟩,⟨(R u65 Z847 65),(R u71 Z2021 71),(R Z4413 u124 124),(R Z6922 u28 28)⟩⟩,⟨⟨(R u65 Z34 65),Z1182,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z5373 u107 107)⟩,⟨(R u71 Z333 71),(R u127 (R u95 Z1589 95) 127),(R u57 Z3033 57),(R (R Z5776 u114 114) u120 120)⟩,⟨Z653,Z1900,Z3524,Z6370⟩,⟨(R u84 Z901 84),(R u121 Z2115 121),(R (R Z4616 u107 107) u124 124),Z7418⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1242 57),(R Z2766 u125 125),(R Z5464 u107 107)⟩,⟨(R u71 Z369 71),(R u1 Z1666 1),(R u127 (R u95 Z3256 95) 127),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u7 Z716 7),(R (R (R Z1945 u46 46) u54 54) u166 166),Z3665,Z6462⟩,⟨Z1023,(R (R Z2188 u74 74) u110 110),(R Z4943 u107 107),(R Z7651 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u127 Z2865 127),(R (R Z5557 u107 107) u124 124)⟩,⟨Z460,(R Z1734 u36 36),Z3372,(R Z5978 u68 68)⟩,⟨(R u48 Z774 48),(R u7 Z1981 7),(R Z4247 u124 124),(R Z6566 u28 28)⟩,⟨Z1075,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5054 u120 120) u124 124),Z1075⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u7 Z1139 7),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z5308 u124 124)⟩,⟨(R u7 Z316 7),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R u121 Z2957 121),(R Z5730 u124 124)⟩,⟨Z620,(R u116 (R u100 Z1856 100) 116),Z3446,(R Z6254 u28 28)⟩,⟨Z859,(R u48 Z2038 48),(R Z4462 u124 124),(R Z6982 u28 28)⟩⟩,⟨⟨(R u1 Z39 1),Z1202,Z2632,(R (R Z5385 u107 107) u115 115)⟩,⟨(R u7 Z337 7),(R u127 (R u95 Z1597 95) 127),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5786 u120 120) u124 124)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1909,Z3551,Z6390⟩,⟨(R Z938 u20 20),(R u121 Z2128 121),(R (R Z4686 u114 114) u124 124),(R Z7526 u28 28)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u57 Z1250 57),(R Z2771 u125 125),(R (R Z5475 u107 107) u114 114)⟩,⟨(R u1 Z389 1),(R u65 Z1694 65),Z3317,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨(R u71 Z736 71),Z1951,Z3756,Z6490⟩,⟨Z1049,Z2196,(R Z4989 u124 124),(R Z7743 u28 28)⟩⟩,⟨⟨Z269,(R Z1336 u94 94),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z5582 u124 124)⟩,⟨Z512,(R u100 Z1749 100),Z3384,(R Z5998 u68 68)⟩,⟨(R u76 Z790 76),(R u7 Z1990 7),(R Z4306 u124 124),Z6650⟩,⟨Z1082,Z2336,(R Z5213 u107 107),Z1082⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),(R u57 Z2509 57),Z5323⟩,⟨(R u71 Z321 71),(R u95 Z1484 95),(R (R u121 Z2964 121) u125 125),(R (R Z5750 u120 120) u124 124)⟩,⟨Z632,Z1871,Z3495,Z6306⟩,⟨Z873,(R u100 Z2069 100),(R Z4581 u124 124),(R Z6996 u28 28)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1208 u20 20),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5395 u124 124)⟩,⟨(R u7 Z341 7),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u126 Z3201 126),(R (R Z5794 u107 107) u124 124)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1920,Z3635,(R Z6410 u28 28)⟩,⟨(R Z969 u115 115),Z2145,(R (R Z4703 u115 115) u124 124),(R Z7590 u28 28)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R u121 Z1270 121),(R (R Z2821 u114 114) u120 120),(R (R Z5494 u114 114) u115 115)⟩,⟨(R u65 Z427 65),(R u65 Z1704 65),Z3323,(R (R (R Z5866 u115 115) u120 120) u124 124)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1963,Z3854,Z6514⟩,⟨Z1056,Z2242,(R (R Z5023 u107 107) u114 114),Z1056⟩⟩,⟨⟨Z288,(R (R (R Z1364 u28 28) u31 31) u155 155),(R u57 Z2940 57),(R (R Z5619 u107 107) u114 114)⟩,⟨(R Z545 u107 107),Z1765,Z3412,(R Z6014 u68 68)⟩,⟨(R Z808 u112 112),(R u7 Z1996 7),Z4332,(R Z6717 u68 68)⟩,⟨Z1105,(R (R Z2346 u110 110) u125 125),(R Z5245 u124 124),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u71 Z1171 71),(R u57 Z2522 57),(R Z5350 u124 124)⟩,⟨(R u71 Z326 71),(R (R Z1498 u94 94) u125 125),(R u57 Z3020 57),(R Z5757 u107 107)⟩,⟨Z647,Z1894,Z3505,Z6346⟩,⟨(R Z886 u20 20),(R u57 Z2089 57),(R Z4592 u107 107),(R Z7217 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1225 84),Z2755,(R (R Z5415 u120 120) u124 124)⟩,⟨(R u71 Z362 71),(R u95 Z1642 95),(R u127 Z3245 127),(R (R (R Z5809 u107 107) u115 115) u124 124)⟩,⟨Z705,Z1925,Z3647,Z6434⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4724 u120 120) u124 124),(R Z7594 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z1279 121),Z2831,(R (R Z5506 u120 120) u124 124)⟩,⟨(R Z436 u74 74),Z1718,Z3353,(R Z5962 u68 68)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z1974 u110 110),(R Z4113 u124 124),(R Z6546 u28 28)⟩,⟨Z1070,(R u100 (R u76 Z2283 76) 100),(R (R Z5044 u114 114) u120 120),Z1070⟩⟩,⟨⟨Z292,(R u84 Z1422 84),(R u57 Z2947 57),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u76 Z591 76),(R u100 Z1792 100),Z3422,(R Z6114 u74 74)⟩,⟨(R u1 Z819 1),(R u71 Z2013 71),(R Z4350 u115 115),(R Z6795 u68 68)⟩,⟨(R Z1123 u94 94),(R u127 Z2441 127),(R Z5275 u124 124),(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1129,(R u48 Z2463 48),(R Z5290 u124 124)⟩,⟨Z297,(R u84 (R u76 Z1434 76) 84),(R u121 Z2953 121),(R Z5715 u124 124)⟩,⟨Z602,(R u100 Z1849 100),Z3441,Z6190⟩,⟨(R u65 Z849 65),(R u71 Z2022 71),(R Z4415 u124 124),(R Z6949 u28 28)⟩⟩,⟨⟨(R u1 Z36 1),Z1191,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z5379 u120 120)⟩,⟨Z334,(R u127 (R u95 Z1592 95) 127),(R u57 Z3034 57),(R (R Z5777 u114 114) u124 124)⟩,⟨Z654,Z1902,Z3545,Z6374⟩,⟨(R u84 Z902 84),(R u121 Z2117 121),(R Z4643 u124 124),(R Z7491 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1244 57),(R Z2767 u125 125),(R Z5467 u114 114)⟩,⟨(R u71 Z370 71),(R u1 Z1672 1),(R u127 (R u95 Z3257 95) 127),(R (R Z5830 u115 115) u124 124)⟩,⟨(R u7 Z720 7),(R (R (R Z1948 u46 46) u54 54) u166 166),Z3691,Z6466⟩,⟨Z1032,Z2190,(R Z4950 u124 124),(R Z7690 u28 28)⟩⟩,⟨⟨Z247,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u127 Z2866 127),(R Z5564 u124 124)⟩,⟨(R Z461 u12 12),(R Z1735 u36 36),Z3373,(R Z5982 u68 68)⟩,⟨(R u48 Z778 48),(R u7 Z1984 7),(R Z4248 u124 124),Z6614⟩,⟨Z1076,(R (R (R Z2319 u46 46) u61 61) u173 173),Z5193,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u7 Z1141 7),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z5310 u120 120) u124 124)⟩,⟨(R u7 Z317 7),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R u121 Z2961 121),(R (R Z5741 u114 114) u124 124)⟩,⟨Z621,(R u116 (R u100 Z1858 100) 116),Z3447,Z6274⟩,⟨Z864,(R u48 Z2044 48),(R Z4463 u124 124),(R Z6993 u28 28)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1203 u20 20),(R (R Z2634 u52 52) u179 179),(R Z5386 u107 107)⟩,⟨(R u7 Z338 7),(R u95 Z1600 95),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5790 u107 107) u114 114)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1911,Z3613,Z6398⟩,⟨(R Z940 u20 20),Z2136,(R (R Z4687 u114 114) u124 124),(R Z7568 u28 28)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1251 57),(R u126 Z2806 126),(R Z5477 u107 107)⟩,⟨(R u1 Z392 1),(R u65 Z1695 65),Z3318,(R (R Z5858 u114 114) u124 124)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1954,Z3818,(R Z6494 u28 28)⟩,⟨Z1051,Z2197,(R Z5010 u124 124),(R Z7754 u28 28)⟩⟩,⟨⟨Z270,(R (R Z1337 u74 74) u94 94),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5584 u120 120) u124 124)⟩,⟨(R Z514 u12 12),(R u100 Z1753 100),Z3385,(R Z6002 u68 68)⟩,⟨(R u76 Z795 76),(R u7 Z1992 7),(R Z4307 u124 124),Z6690⟩,⟨Z1088,(R (R Z2342 u110 110) u125 125),Z5218,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 (R u71 Z1163 71) 95),(R u57 Z2512 57),(R Z5325 u124 124)⟩,⟨(R u71 Z322 71),(R u95 Z1485 95),(R u126 (R u121 Z2997 121) 126),(R Z5753 u107 107)⟩,⟨Z635,Z1879,Z3498,(R Z6310 u28 28)⟩,⟨Z882,(R (R Z2080 u112 112) u120 120),(R Z4582 u124 124),(R Z7000 u28 28)⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z1209 84),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5406 u114 114) u124 124)⟩,⟨(R u7 Z342 7),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R u126 Z3204 126),(R (R (R Z5802 u107 107) u114 114) u115 115)⟩,⟨(R (R Z702 u94 94) u110 110),Z1921,Z3641,Z6418⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2151,(R (R Z4704 u115 115) u124 124),(R Z7591 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 Z1271 121),Z2825,(R (R Z5497 u114 114) u124 124)⟩,⟨(R u65 Z428 65),Z1706,Z3326,(R (R Z5869 u120 120) u124 124)⟩,⟨(R u71 Z746 71),Z1969,Z3866,Z6518⟩,⟨Z1058,(R u48 Z2243 48),(R (R Z5024 u107 107) u115 115),Z1058⟩⟩,⟨⟨Z289,(R u95 Z1379 95),(R u57 Z2941 57),(R (R Z5623 u107 107) u124 124)⟩,⟨(R u76 Z578 76),(R Z1787 u36 36),Z3413,(R Z6018 u68 68)⟩,⟨Z811,(R u71 Z2007 71),(R Z4334 u107 107),(R Z6719 u68 68)⟩,⟨Z1112,Z2401,(R Z5259 u107 107),Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 (R u71 Z1172 71) 95),(R u121 Z2550 121),(R Z5364 u107 107)⟩,⟨(R u71 Z330 71),(R u127 (R u95 Z1583 95) 127),(R u57 Z3021 57),(R (R Z5758 u107 107) u120 120)⟩,⟨Z649,Z1897,Z3506,Z6350⟩,⟨(R Z887 u20 20),(R u57 Z2095 57),(R (R Z4603 u107 107) u115 115),(R Z7297 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1232 u120 120),Z2757,(R Z5429 u124 124)⟩,⟨(R u71 Z363 71),Z1652,(R u127 (R u95 Z3246 95) 127),(R (R Z5812 u107 107) u124 124)⟩,⟨(R u7 Z707 7),Z1928,Z3649,Z6438⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z2183 u110 110),(R Z4935 u124 124),(R Z7596 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z1280 121),Z2832,(R Z5519 u124 124)⟩,⟨Z446,Z1720,Z3355,(R Z5966 u68 68)⟩,⟨Z758,(R Z1975 u110 110),(R Z4115 u124 124),(R Z6550 u28 28)⟩,⟨Z1072,Z2295,(R (R Z5045 u114 114) u124 124),Z1072⟩⟩,⟨⟨Z293,(R u76 Z1423 76),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5645 u115 115) u124 124)⟩,⟨(R u76 (R (R Z593 u68 68) u74 74) 76),(R (R Z1817 u107 107) u115 115),Z3424,(R Z6118 u74 74)⟩,⟨(R u1 Z823 1),(R u71 Z2016 71),(R Z4362 u124 124),(R (R Z6808 u28 28) u68 68)⟩,⟨(R Z1124 u94 94),(R u127 Z2443 127),(R Z5277 u107 107),(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1132 7),(R u48 Z2472 48),(R (R Z5301 u114 114) u124 124)⟩,⟨(R u7 Z304 7),(R u84 (R u76 Z1437 76) 84),(R u121 Z2955 121),(R (R Z5719 u107 107) u114 114)⟩,⟨Z605,(R u116 (R u100 Z1850 100) 116),Z3443,(R Z6194 u28 28)⟩,⟨(R u65 Z854 65),(R u71 Z2023 71),(R Z4416 u124 124),(R Z6961 u28 28)⟩⟩,⟨⟨(R u1 Z37 1),Z1197,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z5380 u124 124)⟩,⟨(R u7 Z335 7),(R u127 (R u95 Z1594 95) 127),(R u127 (R u121 Z3057 121) 127),(R (R Z5781 u115 115) u124 124)⟩,⟨Z657,Z1903,Z3547,Z6382⟩,⟨(R u84 Z904 84),(R u121 Z2119 121),(R Z4644 u124 124),(R Z7502 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1245 57),(R Z2769 u125 125),(R Z5471 u124 124)⟩,⟨(R Z386 u68 68),(R u1 Z1675 1),(R u127 (R Z3258 u125 125) 127),(R Z5833 u124 124)⟩,⟨(R u7 Z723 7),(R (R (R Z1949 u46 46) u54 54) u166 166),Z3694,Z6474⟩,⟨Z1044,Z2191,(R Z4964 u124 124),(R Z7696 u28 28)⟩⟩,⟨⟨Z267,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2874 u115 115) u120 120),(R (R Z5575 u114 114) u124 124)⟩,⟨(R Z462 u12 12),(R u100 Z1739 100),Z3375,(R Z5986 u68 68)⟩,⟨(R Z779 u12 12),(R u7 Z1986 7),Z4273,Z6626⟩,⟨Z1077,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5199 u107 107),Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1145 7),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z5317⟩,⟨(R u71 Z318 71),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R u121 Z2962 121),(R (R Z5745 u115 115) u124 124)⟩,⟨Z628,(R u116 (R u100 Z1861 100) 116),Z3471,Z6294⟩,⟨Z869,(R Z2053 u36 36),(R Z4548 u124 124),(R Z6994 u28 28)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1205 u20 20),Z2719,(R (R Z5387 u107 107) u120 120)⟩,⟨(R u7 Z339 7),Z1606,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5792 u107 107)⟩,⟨Z680,Z1914,Z3632,Z6402⟩,⟨(R Z942 u20 20),Z2138,(R (R Z4688 u114 114) u124 124),(R Z7578 u28 28)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u121 Z1265 121),(R u126 Z2807 126),(R (R Z5479 u107 107) u124 124)⟩,⟨(R u1 Z398 1),(R u65 Z1698 65),Z3319,(R (R (R Z5860 u114 114) u120 120) u124 124)⟩,⟨(R u71 Z740 71),Z1957,Z3823,Z6502⟩,⟨Z1053,Z2198,(R Z5012 u107 107),(R Z7762 u28 28)⟩⟩,⟨⟨Z284,(R (R Z1340 u74 74) u94 94),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5606 u124 124)⟩,⟨(R Z515 u12 12),Z1756,Z3386,(R Z6006 u68 68)⟩,⟨(R u76 Z796 76),(R u7 Z1993 7),(R Z4308 u124 124),Z6698⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z2344 u110 110) u125 125),(R Z5220 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u71 Z1167 71),(R u57 Z2515 57),(R Z5331 u107 107)⟩,⟨(R u71 Z324 71),(R u95 Z1487 95),(R u126 (R u121 Z2998 121) 126),(R (R Z5755 u107 107) u114 114)⟩,⟨Z644,Z1883,Z3500,Z6326⟩,⟨Z884,Z2083,(R Z4583 u124 124),(R (R Z7058 u28 28) u74 74)⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1219 84),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5410 u115 115) u124 124)⟩,⟨(R u7 Z343 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z5803 u107 107) u114 114)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1923,Z3642,Z6422⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4715 u124 124),(R Z7592 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 Z1274 121),Z2826,(R (R Z5501 u115 115) u124 124)⟩,⟨(R u65 Z430 65),Z1712,Z3351,(R Z5954 u68 68)⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z1971 u110 110),Z3868,(R Z6538 u28 28)⟩,⟨Z1064,(R u48 Z2248 48),(R (R Z5027 u107 107) u124 124),Z1064⟩⟩,⟨⟨Z290,(R u95 Z1384 95),(R u57 Z2945 57),(R Z5630 u124 124)⟩,⟨(R u76 Z579 76),(R Z1788 u36 36),Z3417,(R Z6026 u68 68)⟩,⟨(R u1 Z814 1),(R u71 Z2010 71),(R Z4336 u107 107),(R Z6720 u68 68)⟩,⟨Z1118,(R u48 Z2402 48),(R Z5266 u124 124),Z1118⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1174 71),(R u121 Z2551 121),(R Z5370 u120 120)⟩,⟨(R u71 Z331 71),(R u127 (R u95 Z1586 95) 127),(R u57 Z3022 57),(R (R Z5759 u107 107) u124 124)⟩,⟨Z651,Z1898,Z3517,Z6354⟩,⟨(R Z890 u20 20),(R u57 Z2097 57),(R (R Z4613 u107 107) u124 124),(R Z7322 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1235,Z2761,(R Z5441 u124 124)⟩,⟨(R u71 Z364 71),(R Z1658 u94 94),(R u127 (R u95 Z3247 95) 127),(R (R (R Z5814 u107 107) u120 120) u124 124)⟩,⟨(R u7 Z710 7),Z1931,Z3651,Z6446⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z2185 u74 74) u110 110),Z4941,(R Z7633 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1288,Z2838,(R Z5540 u124 124)⟩,⟨Z450,Z1729,Z3357,(R Z5970 u68 68)⟩,⟨(R u48 Z768 48),(R Z1976 u110 110),(R Z4116 u124 124),(R Z6554 u28 28)⟩,⟨Z1073,Z2310,(R (R Z5049 u115 115) u124 124),Z1073⟩⟩,⟨⟨Z294,(R u84 (R u76 Z1428 76) 84),(R u121 Z2949 121),(R Z5648 u124 124)⟩,⟨(R u76 (R (R Z596 u68 68) u74 74) 76),(R u100 Z1845 100),Z3425,(R Z6126 u74 74)⟩,⟨(R u65 Z843 65),(R u71 Z2018 71),(R Z4363 u124 124),(R Z6818 u68 68)⟩,⟨(R Z1126 u94 94),(R (R Z2449 u107 107) u112 112),(R Z5281 u107 107),(R Z1126 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15755 ok15755)
