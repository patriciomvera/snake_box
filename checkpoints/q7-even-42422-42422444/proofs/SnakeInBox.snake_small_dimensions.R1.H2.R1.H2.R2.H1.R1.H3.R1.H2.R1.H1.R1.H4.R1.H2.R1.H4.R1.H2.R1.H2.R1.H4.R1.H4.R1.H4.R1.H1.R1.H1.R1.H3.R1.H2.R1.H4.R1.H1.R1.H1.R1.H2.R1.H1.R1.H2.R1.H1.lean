import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117004867103031372) (lf 57349) (lf 57349)) (node (lf 101166882275492) (lf 819754095341912116) (lf 101166882275492) (lf 101166882275492)) (node (lf 46734814781461) (lf 1026943867054456904) (lf 46734814781461) (lf 46734814781461)) (node (lf 3490077) (lf 747672311913824264) (lf 3490077) (lf 3490077))) (node (node (lf 81000833945388945089052676) (lf 8412490002516081475612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450159) (lf 1116991671688314932) (lf 1450159) (lf 1450159)) (node (lf 69825498701903) (lf 981902374967394390) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440993) (lf 12349243412) (lf 3440993) (lf 3440993))) (node (node (lf 117110136348821) (lf 8043735265026314502172) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 116553870213178) (lf 12684992669) (lf 12684992669)) (node (lf 1621361843598295112) (lf 1130488178260787212) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 94562295316491) (lf 15973417070) (lf 94562295316491) (lf 94562295316491))) (node (node (lf 532509) (lf 94562832351276) (lf 532509) (lf 532509)) (node (lf 927853687049044106) (lf 954875276826345536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 138001058709546) (lf 8523800631) (lf 8523800631)) (lf 117657073008698))) (node (node (node (lf 1204363) (lf 1117010364661170262) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1035926877187342388) (lf 1417261) (lf 1417261)) (node (lf 1540295950055694418) (lf 8412670172889455689804) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3391797) (lf 107761266884616) (lf 3391797) (lf 3391797))) (node (node (lf 1433745) (lf 819740897981153308) (lf 1433745) (lf 1433745)) (node (lf 819754100241744018) (lf 954863182198341686) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610177982670) (lf 1008926171754922074) (lf 122610177982670) (lf 122610177982670)) (node (lf 3424627) (lf 828753600967917590) (lf 3424627) (lf 3424627))) (node (node (lf 963870385950048390) (lf 981870489130188828) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 8456306746) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 1130500273425743892) (lf 69826438324271) (lf 69826438324271)) (node (lf 98959939239947) (lf 999910174930747466) (lf 98959939239947) (lf 98959939239947))) (node (node (lf 11476983971) (lf 1116987273641525292) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1026938369496236096) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 138002266783818) (lf 16712130745) (lf 16712130745)) (lf 112159514787904))) (node (node (node (lf 11074084997) (lf 1035951068658057312) (lf 11074084997) (lf 11074084997)) (node (lf 846773498580123788) (lf 8265060178308352278580) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16644833492) (lf 9150593979034708475980) (lf 16644833492) (lf 16644833492)) (node (lf 3277119) (lf 828747003226963980) (lf 3277119) (lf 3277119))) (node (node (lf 401425) (lf 1026906483658801180) (lf 401425) (lf 401425)) (node (lf 34638307581975) (lf 7822338321638029361206) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 1117015860944126048) (lf 15369789603) (lf 15369789603)) (node (lf 3408255) (lf 122055857782806) (lf 3408255) (lf 3408255))) (node (node (lf 119857237680266) (lf 810742494819418156) (lf 119857237680266) (lf 119857237680266)) (node (lf 125907840311491) (lf 1026938369496236090) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931)) (lf 1026919680415924276)) (node (node (lf 11611185285) (lf 954857687458938924) (lf 11611185285) (lf 11611185285)) (node (lf 16040714443) (lf 1117018059967332416) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640382) (lf 16845979722) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136348502523968))) (node (node (node (lf 4899086345) (lf 1117019160754192486) (lf 4899086345) (lf 4899086345)) (node (lf 12819243183) (lf 963869284760207412) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956382669815962) (lf 8412724220483030745172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490133) (lf 111060070252556) (lf 3490133) (lf 3490133))) (node (node (lf 10403111059) (lf 963856087936204828) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8412697182392592056374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 1130493675550572552) (lf 1892455) (lf 1892455)) (node (lf 954848892238331932) (lf 855777394668585002) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8117414155484147122316) (lf 7822239236948668891180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1477224663142137864) (lf 126450951569466) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056371) (lf 16443015204) (lf 2056371) (lf 2056371)) (lf 963870384875814966)) (node (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 1008921229322190992) (lf 1026937269984591944) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178765) (lf 81372987424776) (lf 3178765) (lf 3178765)) (lf 125353386082376)))) (node (node (node (node (lf 548883) (lf 1008922871206674439) (lf 548883) (lf 548883)) (node (lf 101166882259080) (lf 981883680853540916) (lf 101166882259080) (lf 101166882259080)) (node (lf 1531270608053633044) (lf 123153758814280) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162407) (lf 855785093397463048) (lf 3162407) (lf 3162407))) (node (node (lf 95118293049477) (lf 810733699129049116) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450129) (lf 918834384642457654) (lf 1450129) (lf 1450129)) (node (lf 69825364451407) (lf 1008923972731666518) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457383) (lf 107762072190996) (lf 3457383) (lf 3457383))) (node (node (lf 954862087519248530) (lf 954848890023739420) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956091) (lf 125351036977210) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181262891) (lf 1130507969470382092) (lf 7181262891) (lf 7181262891)) (node (lf 981879282806915079) (lf 114361960628286) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 532497) (lf 981879282807078956) (lf 532497) (lf 532497)) (node (lf 1679437) (lf 112157300195392) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 1130517867088445482) (lf 16712130791) (lf 16712130791)) (lf 125351036928011))) (node (node (node (lf 1597587) (lf 1008926169741606923) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 918833285130944564) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 954875279644983372) (lf 14430134423) (lf 14430134423)) (node (lf 3359031) (lf 9127657480) (lf 3359031) (lf 3359031))) (node (node (lf 1433735) (lf 8043600157037493141532) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 1026920777310011446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321425) (lf 1026940570264436826) (lf 15101321425) (lf 15101321425)) (node (lf 3375481) (lf 882806692101259286) (lf 3375481) (lf 3375481))) (node (node (lf 188425) (lf 9150593952646429409308) (lf 188425) (lf 188425)) (node (lf 14161584323) (lf 1026932871938015290) (lf 14161584323) (lf 14161584323)) (node (lf 16040911055) (lf 1130514567077117972) (lf 16040911055) (lf 16040911055)) (lf 98965375221812)) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989720716) (lf 1008926169741606976) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105595) (lf 1103489673596534846) (lf 2105595) (lf 2105595)) (lf 117657073008704))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 918833288486420532) (lf 3288719403) (lf 3288719403)) (node (lf 50033349713947) (lf 9150611993433217990732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440961) (lf 8191048000041778364428) (lf 3440961) (lf 3440961))) (node (node (lf 11879456909) (lf 85766739329052) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 918834386655871030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1035953267077333092) (lf 1876069) (lf 1876069)) (node (lf 774704900767711243) (lf 12349292570) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 1946378261) (lf 7822230229749414133804) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311429) (lf 1026940568519524410) (lf 125907840311429) (lf 125907840311429)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987)) (lf 98965375500340)) (node (node (lf 15369281669) (lf 963864885371519020) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395977) (lf 126452293746752) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 16846143582) (lf 17249018081) (lf 17249018081)) (lf 9329164352))) (node (node (node (lf 1138699) (lf 8456585227) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 8412724202890844700724) (lf 16040452267) (lf 16040452267)) (node (lf 14832853149) (lf 1008922873220038740) (lf 14832853149) (lf 14832853149)) (node (lf 3424599) (lf 828744804740546580) (lf 3424599) (lf 3424599))) (node (node (lf 7748434236364146507923) (lf 1035913683047874588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 8486511180285328752694) (lf 12416639157) (lf 12416639157)) (node (lf 108203214782563847118798886) (lf 138001058430984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1035913683047514123) (lf 909820590197129258) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 516127) (lf 8486322023603420708908) (lf 516127) (lf 516127)) (node (lf 50032947060803) (lf 8456585274) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 1130534359360454692) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100064887128118)) (node (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 116556688949320) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 666607518621007880) (lf 3244303) (lf 3244303)) (lf 7114129415)))) (node (node (node (node (lf 1138821) (lf 116555346771979) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 98964502691892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916693) (lf 125352782102600) (lf 14295916693) (lf 14295916693)) (node (lf 3309863) (lf 999900281473581064) (lf 3309863) (lf 3309863))) (node (node (lf 7526974222789667537028) (lf 7896017197248293535772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 1008906378532044854) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 1026938371241181270) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3441003) (lf 111060607123476) (lf 3441003) (lf 3441003))) (node (node (lf 1237015) (lf 8412679153700431380508) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 8456241210) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 876621) (lf 1130525561656688652) (lf 876621) (lf 876621)) (node (lf 1035922479140667399) (lf 111063828348996) (lf 1035922479140667399) (lf 1035922479140667399))) (node (node (lf 1335331) (lf 94566456229932) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 981901273039798336) (lf 5167996941) (lf 5167996941)) (node (lf 16577781943) (lf 16845766704) (lf 16577781943) (lf 16577781943)) (lf 9329000506))) (node (node (node (lf 2483101701) (lf 119856096428122) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1008905279020531764) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108007568553951382) (lf 9150548943038434689100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3506487) (lf 1071931485487693832) (lf 3506487) (lf 3506487))) (node (node (lf 1187857) (lf 819740901202378780) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 918834384642572342) (lf 103916265447573) (lf 103916265447573)) (node (lf 1153045214564942032) (lf 119855224012890) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473785) (lf 1071957876451164182) (lf 3473785) (lf 3473785))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064244931) (lf 112158642372666) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040730801) (lf 1130493676490096662) (lf 16040730801) (lf 16040730801)) (lf 963869285632622644)) (node (node (lf 55528894341157) (lf 918828889097732140) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 119855223881792) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 1130514569895690302) (lf 2105565) (lf 2105565)) (lf 125351036977163))) (node (node (node (lf 1105927) (lf 1035953265466703879) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 1558295504352788506) (lf 1117004865827848268) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 93467883945996) (lf 3457353) (lf 3457353))) (node (node (lf 14027202705) (lf 1008892084880932892) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 8486457137089800208438) (lf 101717107957911) (lf 101717107957911)) (node (lf 57731139018789) (lf 1117019159479009382) (lf 57731139018789) (lf 57731139018789)) (node (lf 85765799510027) (lf 855774096133701668) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 86322065875085) (lf 8412526040109193527340) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 1026943867054456890) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007251) (lf 16845586458) (lf 2007251) (lf 2007251)) (lf 98964502642699)) (node (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 954875276826345544) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 16846274670) (lf 3195139) (lf 3195139)) (lf 116557292929096))) (node (node (node (lf 614411) (lf 6641602571436743295004) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1008905281033994292) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 1026937271729553492) (lf 14832804045) (lf 14832804045)) (node (lf 3440987) (lf 675621314945531924) (lf 3440987) (lf 3440987))) (node (node (lf 5704491029) (lf 7822338307344378200092) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475188) (lf 1026920777712959542) (lf 136351858475188) (lf 136351858475188)) (node (lf 130857387704486) (lf 16442785800) (lf 130857387704486) (lf 130857387704486)) (node (lf 1116978477548142603) (lf 12752191550) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 6375596059) (lf 94562832302124) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 117653516124224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 1130507971215212582) (lf 2007221) (lf 2007221)) (lf 100064887291958)) (node (node (lf 12416589991) (lf 819754092523339828) (lf 12416589991) (lf 12416589991)) (node (lf 14295916739) (lf 1035945568885194824) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 8191029983444245594120) (lf 3211543) (lf 3211543)) (lf 9060728904)))) (node (node (node (node (lf 1138823) (lf 1008923973335646294) (lf 1138823) (lf 1138823)) (node (lf 783720904639398026) (lf 963869282075672628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295802005) (lf 136347495776328) (lf 14295802005) (lf 14295802005)) (node (lf 3178801) (lf 7453340364479616499720) (lf 3178801) (lf 3178801))) (node (node (lf 139271) (lf 8486313007608072929308) (lf 139271) (lf 139271)) (node (lf 12148170915) (lf 1116992771199549494) (lf 12148170915) (lf 12148170915)) (node (lf 122610245099727) (lf 1117010363385987158) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342703) (lf 7674755343157132083220) (lf 3342703) (lf 3342703))) (node (node (lf 84023517546408279781031942) (lf 8265123215508996046876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 123151745351738) (lf 12819284142) (lf 12819284142)) (node (lf 630829) (lf 1130493676355878932) (lf 630829) (lf 630829)) (node (lf 1116987273641295883) (lf 130855440597066) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 11208532131) (lf 1008900880974020652) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 116555346772032) (lf 121510062301387) (lf 121510062301387)) (node (lf 206716307161192) (lf 138001461477438) (lf 206716307161192) (lf 206716307161192)) (lf 9060728890))) (node (node (node (lf 2483200005) (lf 119856096591962) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1116991671688036404) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711950549) (lf 981896876067078220) (lf 16711950549) (lf 16711950549)) (node (lf 3440955) (lf 81373255860236) (lf 3440955) (lf 3440955))) (node (node (lf 5435957261) (lf 918820090991296540) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1026920777310076982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3219847) (lf 855766399552307222) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 1116978477548781596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 116555346772026) (lf 55530505183301) (lf 55530505183301)) (node (lf 15973613744) (lf 1130507970141470742) (lf 15973613744) (lf 15973613744)) (lf 1008905279020367879)) (node (node (lf 15369281699) (lf 8265096202707324796972) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 1117015860944044096) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 138001460822078) (lf 1810621) (lf 1810621)) (lf 126453166161984))) (node (node (node (lf 1122439) (lf 125352782102539) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 8265105214304626065460) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956933029675210) (lf 963886876946251860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178833) (lf 909828289194442764) (lf 3178833) (lf 3178833))) (node (node (lf 10134659219) (lf 1116978477548437532) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8486466144289054965814) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155788370116) (lf 1103463281693196296) (lf 134155788370116) (lf 134155788370116)) (node (lf 85770967253020) (lf 828759099868315690) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 846763051944411276) (lf 819749694074175532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874309) (lf 123153758814266) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023635) (lf 1130534358689366042) (lf 2023635) (lf 2023635)) (lf 100059853537291)) (node (node (lf 88859811120685952352403462) (lf 1008900881645305900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206733) (lf 112157300195400) (lf 15101206733) (lf 15101206733)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567)) (lf 119856096297032))) (node (node (node (lf 1663115) (lf 774704902646890524) (lf 1663115) (lf 1663115)) (node (lf 1369121227842879504) (lf 1026919679543509044) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1826911) (lf 116556689129556) (lf 1826911) (lf 1826911)) (node (lf 3277151) (lf 7453178241490100633620) (lf 3277151) (lf 3277151))) (node (node (lf 117108525670547) (lf 8412634117704157593628) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814563866) (lf 100064014712886) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66527500755045) (lf 1130525561388253192) (lf 66527500755045) (lf 66527500755045)) (node (lf 810742500255236140) (lf 936856486981271620) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 253981) (lf 1026915279751823404) (lf 253981) (lf 253981)) (node (lf 120410416455883) (lf 126450682888256) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 1130517866820010022) (lf 8121147479) (lf 8121147479)) (lf 9328721978)) (node (node (lf 11879620745) (lf 8043600170231632674868) (lf 11879620745) (lf 11879620745)) (node (lf 14430134419) (lf 1008926169741606984) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 693629116385280008) (lf 3195163) (lf 3195163)) (lf 1035940071326973963))))) (node (node (node (node (node (lf 548869) (lf 112158642372619) (lf 548869) (lf 548869)) (node (lf 96768164659336) (lf 819754096684089396) (lf 96768164659336) (lf 96768164659336)) (node (lf 186922681647172) (lf 1035951066443415624) (lf 186922681647172) (lf 186922681647172)) (node (lf 3522845) (lf 93467615510536) (lf 3522845) (lf 3522845))) (node (node (lf 81000834017446539126980612) (lf 774704904928591900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 98964503085108) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701855) (lf 8412724221582542372950) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490145) (lf 101165002719252) (lf 3490145) (lf 3490145))) (node (node (lf 117110136283269) (lf 8265096193911231774748) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915929829532) (lf 117653516058682) (lf 103915929829532) (lf 103915929829532)) (node (lf 7449960523) (lf 1130494775330652172) (lf 7449960523) (lf 7449960523)) (node (lf 94567328645164) (lf 936859785516154954) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 794653) (lf 918828887084367916) (lf 794653) (lf 794653)) (node (lf 981897982156300426) (lf 1008918473160097856) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798679) (lf 1130507971483648042) (lf 7986798679) (lf 7986798679)) (lf 119852807700491))) (node (node (node (lf 1335435) (lf 117656200593419) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 98963160563764) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 8486457149184428113996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424565) (lf 111059801817096) (lf 3424565) (lf 3424565))) (node (node (lf 1695889) (lf 819740898383806492) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 963870381587300406) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 8486529214475047567450) (lf 1843297) (lf 1843297)) (node (lf 3506547) (lf 91269531746326) (lf 3506547) (lf 3506547))) (node (node (lf 117659959222406) (lf 8412724189696705167388) (lf 117659959222406) (lf 117659959222406)) (node (lf 5033730115) (lf 954875276826345530) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291535) (lf 1130507970007253012) (lf 69826438291535) (lf 69826438291535)) (lf 98960341893131)) (node (node (lf 12013854883) (lf 94566456295468) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769924) (lf 117654858416192) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249018041) (lf 138003608961118) (lf 17249018041) (lf 17249018041)) (lf 116553870213131))) (node (node (node (lf 13221568645) (lf 1035951066443415563) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 8412634130898297126964) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1794139) (lf 1008918475173527628) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7010456379322219577356) (lf 3350935) (lf 3350935))) (node (node (lf 663569) (lf 85769020981276) (lf 663569) (lf 663569)) (node (lf 65425170161687) (lf 7896125297933001785398) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007363) (lf 123153758896224) (lf 15504007363) (lf 15504007363)) (node (lf 3441023) (lf 10067181590) (lf 3441023) (lf 3441023))) (node (node (lf 981870491076804746) (lf 810742495222071340) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 117654858416186) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 1130493676758532122) (lf 974899) (lf 974899)) (lf 1035926877187244043)) (node (node (lf 15369347237) (lf 8043744281021662281772) (lf 15369347237) (lf 15369347237)) (node (lf 16040845519) (lf 125352782102592) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 16443375696) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 136347495432203))) (node (node (node (lf 9740205138888510980100) (lf 126452293746699) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 8412697181293080428596) (lf 16040468655) (lf 16040468655)) (node (lf 15101305051) (lf 8486511196778003169364) (lf 15101305051) (lf 15101305051)) (node (lf 3539285) (lf 909804097522712588) (lf 3539285) (lf 3539285))) (node (node (lf 12013723795) (lf 981870486714122268) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8486484158687564480566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029942616103) (lf 1130494775062216712) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870486713761803) (lf 8781505956480817807402) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 990895282651824268) (lf 7896026213243641315372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1477237857281671176) (lf 1117019159478976570) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1859795) (lf 16845668388) (lf 1859795) (lf 1859795)) (lf 963870385144250422)) (node (node (lf 15503646887) (lf 1026915281496997932) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 1035944469373550664) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 7453151213295266594824) (lf 3195149) (lf 3195149)) (lf 125351037042699)))) (node (node (node (node (lf 548899) (lf 1008922871206674443) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1008905279020417076) (lf 1400875) (lf 1400875)) (node (lf 186922681532436) (lf 1035953265466703944) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211559) (lf 882806691161735176) (lf 3211559) (lf 3211559))) (node (node (lf 112711552835717) (lf 810733699665920028) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 954863182198292534) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 8486529212276024311894) (lf 69825364418639) (lf 69825364418639)) (node (lf 3539303) (lf 7453367392674450538516) (lf 3539303) (lf 3539303))) (node (node (lf 954862087049461892) (lf 9150539909450900865052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956087) (lf 126450682822714) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 16845471756) (lf 61030076604459) (lf 61030076604459)) (node (lf 981879286095626284) (lf 122058542137406) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 794641) (lf 1008900880973955116) (lf 794641) (lf 794641)) (node (lf 44535388921925) (lf 1117004865827602496) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130775) (lf 1130525563669954602) (lf 16712130775) (lf 16712130775)) (lf 126450682773515))) (node (node (node (lf 1597603) (lf 1026940568519524363) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 954862082686779444) (lf 3020251173) (lf 3020251173)) (node (lf 16577716439) (lf 8412679180088710447180) (lf 16577716439) (lf 16577716439)) (node (lf 3408183) (lf 130851011411976) (lf 3408183) (lf 3408183))) (node (node (lf 1695879) (lf 8264961085922410414108) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 1035927976698970166) (lf 169328347742228) (lf 169328347742228)) (node (lf 17248821471) (lf 9150621008329054142554) (lf 17248821471) (lf 17248821471)) (node (lf 3408249) (lf 12349259798) (lf 3408249) (lf 3408249))) (node (node (lf 172041) (lf 1008892086894460956) (lf 172041) (lf 172041)) (node (lf 15235326147) (lf 1035940071326974010) (lf 15235326147) (lf 15235326147)) (node (lf 16040911023) (lf 134700107366420) (lf 16040911023) (lf 16040911023)) (lf 918833289358835764)) (node (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 1026940568519524416) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 1130511271360757822) (lf 2056413) (lf 2056413)) (lf 119852807749643))) (node (node (node (lf 11074183301) (lf 1117015860944044043) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 8043735278220454035508) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224275530) (lf 1026932873683042380) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522881) (lf 8781343810401557757964) (lf 3522881) (lf 3522881))) (node (node (lf 14026940557) (lf 954848888547180572) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 918834387998048310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778806309) (lf 1117018059967381604) (lf 6778806309) (lf 6778806309)) (node (lf 774704907143184412) (lf 104463939911706) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 1946378253) (lf 7896017206044386557996) (lf 1946378253) (lf 1946378253)) (node (lf 125908377182341) (lf 119853881704506) (lf 125908377182341) (lf 125908377182341)) (node (lf 1666396739890462770) (lf 138001058578458) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116991672695062580)) (node (node (lf 125906229502117) (lf 9150548925446248644652) (lf 125906229502117) (lf 125906229502117)) (node (lf 101553310987325458780586000) (lf 136347495776320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105569) (lf 2007144) (lf 2105569) (lf 2105569)) (lf 112159246352456))) (node (node (node (lf 106507) (lf 9329164394) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 8486511179185817124916) (lf 16040452263) (lf 16040452263)) (node (lf 15101305045) (lf 8486529211176512684116) (lf 15101305045) (lf 15101305045)) (node (lf 3490135) (lf 7010438369321756573716) (lf 3490135) (lf 3490135))) (node (node (lf 1220629) (lf 85769021095964) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 1008906379203444790) (lf 136901614297269) (lf 136901614297269)) (node (lf 13208400238713586335782) (lf 1130507969201946632) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 85769020735495) (lf 12349472816) (lf 85769020735495) (lf 85769020735495))) (node (node (lf 778271) (lf 819749697295401004) (lf 778271) (lf 778271)) (node (lf 58829979623499) (lf 136347898544186) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 1130496976098770982) (lf 2040053) (lf 2040053)) (lf 1116992772475125814)) (node (node (lf 11879637157) (lf 94566456573996) (lf 11879637157) (lf 11879637157)) (node (lf 5839151171) (lf 981902372551442504) (lf 5839151171) (lf 5839151171)) (node (lf 3260687) (lf 828744803935240200) (lf 3260687) (lf 3260687)) (lf 9060565064)))) (node (node (node (node (lf 1204357) (lf 116557561544788) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 98960878862388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 126450951569480) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162411) (lf 101164197412872) (lf 3162411) (lf 3162411))) (node (node (lf 7527046280383705464964) (lf 8043591149838238384156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 1026920777309962294) (lf 3959840803) (lf 3959840803)) (node (lf 123710025195735) (lf 1035945569153761366) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457387) (lf 114359142055956) (lf 3457387) (lf 3457387))) (node (node (lf 3691175955) (lf 8486466129995403804700) (lf 3691175955) (lf 3691175955)) (node (lf 12819284142) (lf 112155286896698) (lf 12819284142) (lf 12819284142)) (node (lf 876589) (lf 1130534357749841932) (lf 876589) (lf 876589)) (node (lf 1035922479140667403) (lf 114362363281476) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 2617548835) (lf 918828887084433452) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1008922871206674496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 1130514568956166192) (lf 16577650871) (lf 16577650871)) (lf 136348502523962))) (node (node (node (lf 4630585349) (lf 1117012563684425818) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511147) (lf 1026919677798449204) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101255893) (lf 963882478899740748) (lf 15101255893) (lf 15101255893)) (node (lf 3522871) (lf 6272559594774731063308) (lf 3522871) (lf 3522871))) (node (node (lf 1140957193) (lf 819740902544556060) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 954863182198407222) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859683) (lf 1117012562812010586) (lf 1859683) (lf 1859683)) (node (lf 3506553) (lf 104463671476246) (lf 3506553) (lf 3506553))) (node (node (lf 50031738740763) (lf 1026906485403975708) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 981901273039798330) (lf 1613893) (lf 1613893)) (node (lf 17248690353) (lf 1130494776001740822) (lf 17248690353) (lf 17248690353)) (lf 981883683873701940)) (node (node (lf 10773348923200854310916) (lf 9150503889449974857772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 1026943867054456896) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 1130517868430622782) (lf 2105533) (lf 2105533)) (lf 125353654517824))) (node (node (node (lf 73735) (lf 1035953265466703883) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 954862084163272756) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287405265141786) (lf 112158642618444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195211) (lf 828759097855049740) (lf 3195211) (lf 3195211))) (node (node (lf 1204243) (lf 1026906483658850332) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 954863183674900534) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778560549) (lf 1117019159881777254) (lf 6778560549) (lf 6778560549)) (node (lf 85771235573788) (lf 93469628776486) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 103914386186389) (lf 8486313016404165951532) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 1035951066443415610) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219)) (lf 98965375664180)) (node (node (lf 56628540137507) (lf 981879285223211052) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085573325) (lf 963882476215304264) (lf 123709085573325) (lf 123709085573325)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163)) (lf 116553870278667))) (node (node (node (lf 1155211) (lf 6715389547731715719196) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 8486529193584326639668) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803997) (lf 9150621005030519259220) (lf 14832803997) (lf 14832803997)) (node (lf 3490139) (lf 6272586620770541846548) (lf 3490139) (lf 3490139))) (node (node (lf 5704687637) (lf 7896125283639350624284) (lf 5704687637) (lf 5704687637)) (node (lf 34638576050203) (lf 1026920779055136822) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255434215590) (lf 16845438984) (lf 135255434215590) (lf 135255434215590)) (node (lf 1116978478823964700) (lf 1071961177267748926) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 4228112407) (lf 918828887084318764) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 119852807815232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 16443031590) (lf 2023543) (lf 2023543)) (lf 4295442443)) (node (node (lf 11879637129) (lf 7527091336166825705524) (lf 11879637129) (lf 11879637129)) (node (lf 14295916691) (lf 117654858416200) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 675614717875765256) (lf 3227927) (lf 3227927)) (lf 981896874993221643)))) (node (node (node (node (lf 1204359) (lf 1035945568885194763) (lf 1204359) (lf 1204359)) (node (lf 95669055742090) (lf 981883680853590068) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002017000365523092) (lf 8456585288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211569) (lf 7674701293364533772296) (lf 3211569) (lf 3211569))) (node (node (lf 81605370723245044590002182) (lf 810733701947621404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 100064014319670) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373654) (lf 8412724223781565628506) (lf 123160269373654) (lf 123160269373654)) (node (lf 3482023) (lf 909808495569223700) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 8412697168098940895260) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 125351037042746) (lf 12819284142) (lf 12819284142)) (node (lf 1957999) (lf 1103473178103300116) (lf 1957999) (lf 1957999)) (node (lf 1116987274916986924) (lf 122059750096976) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 11476967587) (lf 1026915279751938092) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1117009263874179136) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161192) (lf 134703329247300) (lf 206716307161192) (lf 206716307161192)) (lf 8456192011))) (node (node (node (lf 4630814725) (lf 1026943869403299936) (lf 4630814725) (lf 4630814725)) (node (lf 103915460010125) (lf 98964502806580) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034138836) (lf 9150566957436944203852) (lf 15034138836) (lf 15034138836)) (node (lf 3473723) (lf 7453151215494289850380) (lf 3473723) (lf 3473723))) (node (node (lf 139273) (lf 954848888547131420) (lf 139273) (lf 139273)) (node (lf 9002857884217955877012) (lf 100062672257078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7181459523) (lf 1026943868799320160) (lf 7181459523) (lf 7181459523)) (node (lf 3416479) (lf 107762206408726) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897410068490) (lf 85770363551772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 116556688949306) (lf 55531042054213) (lf 55531042054213)) (node (lf 140753461969072) (lf 16845553686) (lf 140753461969072) (lf 140753461969072)) (lf 1008905279020367883)) (node (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 123153758814272) (lf 14966989007) (lf 14966989007)) (node (lf 1153058959936684220) (lf 1130534361105285182) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 7114063883))) (node (node (node (lf 1237127) (lf 126450951569419) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 8412679166894570913844) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675162) (lf 8265123246295321624660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375445) (lf 936849886958714892) (lf 3375445) (lf 3375445))) (node (node (lf 10403094675) (lf 85770363207708) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 963870382929657910) (lf 105015642742935) (lf 105015642742935)) (node (lf 134155788370084) (lf 1130484879457419272) (lf 134155788370084) (lf 134155788370084)) (node (lf 85771235688476) (lf 12349423658) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 990878240020267148) (lf 819749694476828716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 125351439925306) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023603) (lf 1130494776941264932) (lf 2023603) (lf 2023603)) (lf 100064886784054)) (node (node (lf 12282290339) (lf 1008900882987483180) (lf 12282290339) (lf 12282290339)) (node (lf 123709085556881) (lf 1117004865827602504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 76974940848136) (lf 3383707) (lf 3383707)) (lf 123154362794056))) (node (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430800) (lf 1035926877456089140) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53332690034775) (lf 8265123247394833252438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 693635713455046676) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 918820093004709916) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414162721943142426) (lf 1116992771602710582) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273498697) (lf 134699302060040) (lf 57731273498697) (lf 57731273498697)) (node (lf 819749699509993516) (lf 13557497930) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 6509813789) (lf 1035922479140782124) (lf 6509813789) (lf 6509813789)) (node (lf 120410282221763) (lf 7114129472) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447)) (lf 112155286781963)) (node (node (lf 12416491657) (lf 8264961099116549947444) (lf 12416491657) (lf 12416491657)) (node (lf 14698569923) (lf 1026940568519524424) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 90169080578056) (lf 3277083) (lf 3277083)) (lf 112157300195335))))) (node (node (node (node (node (lf 286727) (lf 963886874261880843) (lf 286727) (lf 286727)) (node (lf 101166211170440) (lf 98960341942324) (lf 101166211170440) (lf 101166211170440)) (node (lf 186922681647124) (lf 123152416637000) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178789) (lf 765686710423339016) (lf 3178789) (lf 3178789))) (node (node (lf 95118293082253) (lf 6715425576528734748700) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450157) (lf 100059853570102) (lf 1450157) (lf 1450157)) (node (lf 52232909938767) (lf 8486511197877514797142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 810733704834072708) (lf 8412670146501176623132) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 119852807749690) (lf 1564735) (lf 1564735)) (node (lf 7449960491) (lf 1130496974353940492) (lf 7449960491) (lf 7449960491)) (node (lf 94567060275244) (lf 107764890763326) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 6509797393) (lf 954857684640202796) (lf 6509797393) (lf 6509797393)) (node (lf 981896882577490058) (lf 1026932871938015296) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 16845717546) (lf 7986798647) (lf 7986798647)) (lf 119856096297018))) (node (node (node (lf 1597579) (lf 117657073336406) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1116991671687970868) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949585891350) (lf 954875278302806092) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3506485) (lf 114358336749576) (lf 3506485) (lf 3506485))) (node (node (lf 1433739) (lf 819740898920677404) (lf 1433739) (lf 1433739)) (node (lf 169328347856932) (lf 981884780365217846) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510338129) (lf 1026940568922259546) (lf 6510338129) (lf 6510338129)) (node (lf 3539315) (lf 7453250300183650320406) (lf 3539315) (lf 3539315))) (node (node (lf 188437) (lf 8486511165991677591580) (lf 188437) (lf 188437)) (node (lf 5570601027) (lf 981896874993221690) (lf 5570601027) (lf 5570601027)) (node (lf 69826438291503) (lf 1103489670777962516) (lf 69826438291503) (lf 69826438291503)) (lf 98965375156276)) (node (node (lf 15235080355) (lf 7822338316140471222316) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769868) (lf 1117010363385823296) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153058410315284664) (lf 16443179112) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 117656804573248))) (node (node (node (lf 10000375941) (lf 1035951068926492768) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580074636) (lf 918833287144243252) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232909905947) (lf 8486529206778466173004) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375425) (lf 84671790792716) (lf 3375425) (lf 3375425))) (node (node (lf 5436219409) (lf 1116978477548388380) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 8412634131997808754742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15504007331) (lf 1035953265735155812) (lf 15504007331) (lf 15504007331)) (node (lf 3506559) (lf 130851950936086) (lf 3506559) (lf 3506559))) (node (node (lf 119857170497674) (lf 810742495758942252) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377247941) (lf 117656200593466) (lf 125908377247941) (lf 125908377247941)) (node (lf 811091) (lf 1130494776270176282) (lf 811091) (lf 811091)) (lf 98963160465415)) (node (node (lf 12148056197) (lf 8412679162496524402732) (lf 12148056197) (lf 12148056197)) (node (lf 1071978771065200842) (lf 126450951569472) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1720444884026638398) (lf 16846028880) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 136348770959424))) (node (node (node (lf 9731907717) (lf 136347495776267) (lf 9731907717) (lf 9731907717)) (node (lf 11745452199) (lf 981883681927544884) (lf 11745452199) (lf 11745452199)) (node (lf 14832853205) (lf 1008922871877861460) (lf 14832853205) (lf 14832853205)) (node (lf 3359063) (lf 5682272796012252938260) (lf 3359063) (lf 3359063))) (node (node (lf 14161207443) (lf 1008892084880998428) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 981884782781349942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029808365607) (lf 1130496974085505032) (lf 61029808365607) (lf 61029808365607)) (node (lf 1026906483658555403) (lf 11409358890) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 253979) (lf 8043600165833586163756) (lf 253979) (lf 253979)) (node (lf 1663051) (lf 126452293746746) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130514568150859812) (lf 1859763) (lf 1859763)) (lf 981884783653765174)) (node (node (lf 127005875298467) (lf 1035922479409578028) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 116555346772040) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383)) (lf 126452897726536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937269984591883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1026919677798334516) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832804051) (lf 125351439925320) (lf 14832804051) (lf 14832804051)) (node (lf 3227943) (lf 12349145096) (lf 3227943) (lf 3227943))) (node (node (lf 112711552966797) (lf 7527082315773431414812) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 963870381587251254) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418591) (lf 1026938369899003990) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211625) (lf 7674728321559367811092) (lf 3211625) (lf 3211625))) (node (node (lf 7822230220957683957892) (lf 954848891365916700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823216705591) (lf 7114063930) (lf 69823216705591) (lf 69823216705591)) (node (lf 13355938164155175485482) (lf 1130514566540247052) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1008900880973791243) (lf 12751536190) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 794689) (lf 1026915279751872556) (lf 794689) (lf 794689)) (node (lf 44535388921869) (lf 112158642372672) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 1130534359763107882) (lf 16712130743) (lf 16712130743)) (lf 7114014727))) (node (node (node (lf 7158066364012550996100) (lf 1035947767908483083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 963869282075738164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 8486466156383682871372) (lf 14967038103) (lf 14967038103)) (node (lf 3424567) (lf 909801898499457032) (lf 3424567) (lf 3424567))) (node (node (lf 1695919) (lf 8412535038512355262492) (lf 1695919) (lf 1695919)) (node (lf 101716973740181) (lf 100062672191542) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305041) (lf 1035947769519194202) (lf 15101305041) (lf 15101305041)) (node (lf 3424633) (lf 999900282413105174) (lf 3424633) (lf 3424633))) (node (node (lf 1269787) (lf 8486529180390187106332) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 112157300195386) (lf 14161633475) (lf 14161633475)) (node (lf 131407076245678) (lf 137998642249748) (lf 131407076245678) (lf 131407076245678)) (lf 954862082686615563)) (node (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 119853881704512) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 16443228222) (lf 2056381) (lf 2056381)) (lf 119856096297024))) (node (node (node (lf 13221666949) (lf 1117015862219309152) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 8265096207105371308084) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275482) (lf 1035940071595622476) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 11879456905) (lf 963856087936139292) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 8265096208204882935862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258181) (lf 125352782151780) (lf 7047258181) (lf 7047258181)) (node (lf 810733698323546123) (lf 828755800930730020) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 1946329101) (lf 8043591158634331406380) (lf 1946329101) (lf 1946329101)) (node (lf 1026937276964839618) (lf 1117012562409111610) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669)) (lf 1116991671687872523)) (node (node (lf 125906229436549) (lf 8265123224305089069100) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396576851988690042896) (lf 8456585280) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162371) (lf 2056296) (lf 3162371) (lf 3162371)) (lf 112159514787912))) (node (node (node (lf 221195) (lf 136348502573176) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1008905279691817012) (lf 16040583343) (lf 16040583343)) (node (lf 15101305037) (lf 1026937270387376212) (lf 15101305037) (lf 15101305037)) (node (lf 3359067) (lf 82473304375316) (lf 3359067) (lf 3359067))) (node (node (lf 3556941843) (lf 1116978477548503068) (lf 3556941843) (lf 3556941843)) (node (lf 16711622839) (lf 1008906380545622070) (lf 16711622839) (lf 16711622839)) (node (lf 135255904018658) (lf 1103489669972656136) (lf 135255904018658) (lf 135255904018658)) (node (lf 85769020735499) (lf 11812012080) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 2080595991) (lf 819749698637578284) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 112155286896704) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 1130500274633703462) (lf 2007269) (lf 2007269)) (lf 100064618856502)) (node (node (lf 12416508069) (lf 1116987274044571692) (lf 12416508069) (lf 12416508069)) (node (lf 14430150867) (lf 1008923970718318664) (lf 14430150867) (lf 14430150867)) (node (lf 3293455) (lf 82472499068936) (lf 3293455) (lf 3293455)) (lf 136348502523976)))) (node (node (node (node (lf 1335429) (lf 1117009265149542484) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 918833285130879028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832804037) (lf 1117019159478976584) (lf 14832804037) (lf 14832804037)) (node (lf 3195179) (lf 1071957875511640072) (lf 3195179) (lf 3195179))) (node (node (lf 7527046286980976582794) (lf 8264952078723155656732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 1035927976698921014) (lf 3959840787) (lf 3959840787)) (node (lf 123710025195727) (lf 9150621006130030886998) (lf 123710025195727) (lf 123710025195727)) (node (lf 3285391) (lf 122055723565076) (lf 3285391) (lf 3285391))) (node (node (lf 3691241495) (lf 963856089278496796) (lf 3691241495) (lf 3691241495)) (node (lf 1564854) (lf 116553870278714) (lf 1564854) (lf 1564854)) (node (lf 827469) (lf 1130488178797658132) (lf 827469) (lf 827469)) (node (lf 1035922481624170540) (lf 13154189380) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 2885984291) (lf 954857684640268332) (lf 2885984291) (lf 2885984291)) (node (lf 12248998395249496195084) (lf 1026937269984591936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117028512710705334) (lf 1130517867491098672) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 136347495383051))) (node (node (node (lf 2483134469) (lf 119855828156506) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1035926877187407924) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711868629) (lf 8265123241897275113548) (lf 16711868629) (lf 16711868629)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035))) (node (node (lf 139277) (lf 85766202408988) (lf 139277) (lf 139277)) (node (lf 9002857885867424759972) (lf 963870381587365942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3539321) (lf 7674701301061115166742) (lf 3539321) (lf 3539321))) (node (node (lf 85231410240267290920763402) (lf 9150620974244193681436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336097181763) (lf 1008922871206674490) (lf 42336097181763) (lf 42336097181763)) (node (lf 17181819088) (lf 1130496975025029142) (lf 17181819088) (lf 17181819088)) (lf 981883680853491723)) (node (node (lf 11611185315) (lf 918828890439909420) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 1035951066443415616) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261)) (lf 126452897726528))) (node (node (node (lf 188423) (lf 1117018059967332363) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 1117004866230616140) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293515) (lf 882806691430170636) (lf 3293515) (lf 3293515))) (node (node (lf 5570207763) (lf 1035913683047809052) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091735) (lf 954863185017077814) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134550210374361710628) (lf 136347898544234) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 85766202163211) (lf 7453250308979743342630) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 121506572230797) (lf 810742498040643628) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 123152416636986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056439) (lf 1130517866014703642) (lf 2056439) (lf 2056439)) (lf 100059450884107)) (node (node (lf 10846928735012479320070) (lf 8412724198492798189612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448525) (lf 1026932871938015304) (lf 14027448525) (lf 14027448525)) (node (lf 3449251) (lf 1130525566220091472) (lf 3449251) (lf 3449251)) (lf 117656804573256))) (node (node (node (lf 1269899) (lf 774704901707366428) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 1026919678201331764) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832738461) (lf 1035944470984310868) (lf 14832738461) (lf 14832738461)) (node (lf 3539291) (lf 7010456383720266088468) (lf 3539291) (lf 3539291))) (node (node (lf 46732801187861) (lf 8043699236229295472668) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 1035927976967716918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135255904018598) (lf 1130514566271811592) (lf 135255904018598) (lf 135255904018598)) (node (lf 85770362912779) (lf 13154844740) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 6375596055) (lf 981879282807029804) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 123151745351744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 16845684774) (lf 8523817079) (lf 8523817079)) (lf 9328656442)) (node (node (lf 12416508041) (lf 7822239241346715402292) (lf 12416508041) (lf 12416508041)) (node (lf 14698602707) (lf 1117010363385823304) (lf 14698602707) (lf 14698602707)) (node (lf 3293463) (lf 828747002958528520) (lf 3293463) (lf 3293463)) (lf 1026932871938015243)))) (node (node (node (node (lf 1335431) (lf 117654858416139) (lf 1335431) (lf 1335431)) (node (lf 94569476931722) (lf 1008905279020466228) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761367) (lf 136347898544200) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 8191210127429340741640) (lf 3244337) (lf 3244337))) (node (node (lf 1187979) (lf 9150395794262824747036) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 100060390490166) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373646) (lf 8486511200076538052698) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359091) (lf 999880488116797460) (lf 3359091) (lf 3359091))) (node (node (lf 100065692762246) (lf 8486484144393913319452) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592305) (lf 7114129466) (lf 4362592305) (lf 4362592305)) (node (lf 69826438324327) (lf 1130496974890811412) (lf 69826438324327) (lf 69826438324327)) (node (lf 94566456066059) (lf 13959495760) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 12013838499) (lf 1035922479140896812) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 116556688949312) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924214) (lf 2007224) (lf 25233924214) (lf 25233924214)) (lf 9329164346))) (node (node (node (lf 9463472261) (lf 1026943867054456843) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580123812) (lf 7822338320538517733428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16644751572) (lf 981896877409255500) (lf 16644751572) (lf 16644751572)) (node (lf 3506491) (lf 7674512144379207122956) (lf 3506491) (lf 3506491))) (node (node (lf 3288473609) (lf 981870486714007580) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 1116992771199664182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15504023779) (lf 9150621011627589025888) (lf 15504023779) (lf 15504023779)) (node (lf 3359103) (lf 111060741341206) (lf 3359103) (lf 3359103))) (node (node (lf 120407060603027) (lf 1116978477951549468) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 981902372551442490) (lf 55531042086981) (lf 55531042086981)) (node (lf 17181573296) (lf 1130514567211335702) (lf 17181573296) (lf 17181573296)) (lf 1026919677798285319)) (node (node (lf 125906229436579) (lf 8486457131592242069548) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040730831) (lf 1035953265466703936) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 16443277380) (lf 69826438225983) (lf 69826438225983)) (lf 9329000512))) (node (node (node (lf 1368199) (lf 126453166194790) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 8486466143189543338036) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956933029609626) (lf 8412697198885266473044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391829) (lf 7453340366678639755276) (lf 3391829) (lf 3391829))) (node (node (lf 12013707411) (lf 918820090991411228) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 963870384271835190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099004218327990436) (lf 1130485978969063432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 918820095219302428) (lf 104465013653546) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 990895282651873428) (lf 819749695013699628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259970569) (lf 1117018059967332410) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 1130500274499485732) (lf 2056419) (lf 2056419)) (lf 100064618414134)) (node (node (lf 15503515811) (lf 8486529189186280128556) (lf 15503515811) (lf 15503515811)) (node (lf 14027432081) (lf 112158642372680) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 5682263782215928414216) (lf 3178761) (lf 3178761)) (lf 123154631229512))) (node (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701915) (lf 8412697199984778100822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375457) (lf 828755799856988180) (lf 3375457) (lf 3375457))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 4832362554) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755017) (lf 137997836943368) (lf 66527500755017) (lf 66527500755017)) (node (lf 94561892663307) (lf 13960151120) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 532511) (lf 94565114003500) (lf 532511) (lf 532511)) (node (lf 120410416439491) (lf 136347495497792) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800679) (lf 1130534359494672422) (lf 8523800679) (lf 8523800679)) (lf 116553870163979)) (node (node (lf 12416589961) (lf 8412535051706494795828) (lf 12416589961) (lf 12416589961)) (node (lf 14698569875) (lf 1117012562409111624) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 828753600028393480) (lf 3293467) (lf 3293467)) (lf 112159515033676))))) (node (node (node (node (node (lf 286739) (lf 981901276059746388) (lf 286739) (lf 286739)) (node (lf 101166882275464) (lf 98960878813236) (lf 101166882275464) (lf 101166882275464)) (node (lf 1531270608053633044) (lf 1117015860944044104) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227941) (lf 96766150443016) (lf 3227941) (lf 3227941))) (node (node (lf 112711552868493) (lf 810733698726395932) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 100060390441014) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 1008923971389489238) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391845) (lf 8191210134026410508308) (lf 3391845) (lf 3391845))) (node (node (lf 954848892909928580) (lf 8486457122796149047324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 123151745286202) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459499) (lf 1130500272888872972) (lf 7181459499) (lf 7181459499)) (node (lf 918828891312324652) (lf 882809987549134910) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 6510092317) (lf 963864884029161516) (lf 6510092317) (lf 6510092317)) (node (lf 981897982089117834) (lf 1035940071326974016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575)) (lf 123154631229498))) (node (node (node (lf 1335443) (lf 1008926169741606919) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 98964502741044) (lf 3288703019) (lf 3288703019)) (node (lf 1540295950055694358) (lf 9150539935839179931724) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3522869) (lf 122054918258696) (lf 3522869) (lf 3522869))) (node (node (lf 1695883) (lf 7527091322972686172188) (lf 1695883) (lf 1695883)) (node (lf 169328347856916) (lf 1008906378532094006) (lf 169328347856916) (lf 169328347856916)) (node (lf 193520556818512) (lf 9150612001129799385178) (lf 193520556818512) (lf 193520556818512)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 1543675913) (lf 1008892085552283676) (lf 1543675913) (lf 1543675913)) (node (lf 13624713411) (lf 1008918473160097850) (lf 13624713411) (lf 13624713411)) (node (lf 13503516619794991923246) (lf 16845537300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98965106786356)) (node (node (lf 12013887651) (lf 7896125292435443646508) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 117656200593472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056411) (lf 16845832296) (lf 2056411) (lf 2056411)) (lf 117653516058635))) (node (node (node (lf 11074117765) (lf 123152416636939) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150503893848021368884) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 1026932872340865100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193))) (node (node (lf 9731940489) (lf 85770363158556) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 8486421108292781178934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1035953273856082082) (lf 9150621013826612281444) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539327) (lf 765696606027989018) (lf 3539327) (lf 3539327))) (node (node (lf 1286173) (lf 7527082324569524437036) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1008926169741606970) (lf 117111747289221) (lf 117111747289221)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059)) (lf 98963160465419)) (node (node (lf 15369412773) (lf 8486466138791496826924) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 1117019159478976576) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 16443490398) (lf 2105593) (lf 2105593)) (lf 8456241163))) (node (node (node (lf 79174032212100) (lf 136348770959466) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 981883683269722164) (lf 12819226795) (lf 12819226795)) (node (lf 14832853197) (lf 9150593983432754987092) (lf 14832853197) (lf 14832853197)) (node (lf 3408215) (lf 6272568606372032331796) (lf 3408215) (lf 3408215))) (node (node (lf 12013756563) (lf 1026906483658915868) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8412724203990356328502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400242012188368994) (lf 1130500272620437512) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 1026906486276390940) (lf 130853293113386) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 253975) (lf 8412535047308448284716) (lf 253975) (lf 253975)) (node (lf 50033081294923) (lf 136347495776314) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 134701181108260) (lf 1728691) (lf 1728691)) (lf 1035927979182309430)) (node (node (lf 127005875364007) (lf 9150620983040286703660) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107603027) (lf 1117009263874179144) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 8191020976244990836744) (lf 3211535) (lf 3211535)) (lf 126450682888203)))) (node (node (node (node (lf 1106053) (lf 1035944469373550603) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 98963160514612) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916741) (lf 1117018059967332424) (lf 14295916741) (lf 14295916741)) (node (lf 3260711) (lf 909828288926007304) (lf 3260711) (lf 3260711))) (node (node (lf 6346382602072256233604) (lf 7822230220953321111580) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 981884780365168694) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 9150611998930776129622) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342697) (lf 882786897804951572) (lf 3342697) (lf 3342697))) (node (node (lf 954862087519248516) (lf 8043744272225569259548) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823216705583) (lf 136347495432250) (lf 69823216705583) (lf 69823216705583)) (node (lf 876645) (lf 1130517865075179532) (lf 876645) (lf 876645)) (node (lf 1026915282369413164) (lf 909831585313407038) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 6510092305) (lf 94565114052652) (lf 6510092305) (lf 6510092305)) (node (lf 42336231399437) (lf 963886874261880896) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 1130507971886301232) (lf 16577781975) (lf 16577781975)) (lf 7114014731))) (node (node (node (lf 872488965) (lf 119853881704459) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 981883680853655604) (lf 3288703013) (lf 3288703013)) (node (lf 16577650839) (lf 963882477557563468) (lf 16577650839) (lf 16577650839)) (node (lf 3473719) (lf 999873891047030792) (lf 3473719) (lf 3473719))) (node (node (lf 927837190414745734) (lf 8486322014807327686684) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 99517816152213) (lf 1116992771199598646) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821457) (lf 1117012562409242714) (lf 17248821457) (lf 17248821457)) (node (lf 3449251) (lf 101165136936982) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1026906484061798428) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 17248936145) (lf 1130534358286712852) (lf 17248936145) (lf 17248936145)) (lf 954862086377865268)) (node (node (lf 55528894275619) (lf 8486421102795223040044) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 1117012562409111616) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 16845881406) (lf 2105589) (lf 2105589)) (lf 123151745286155))) (node (node (node (lf 13221798021) (lf 123153758814219) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8412670159695316156468) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224209946) (lf 9150621000632472748108) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424585) (lf 828755799320117260) (lf 3424585) (lf 3424585))) (node (node (lf 14026940553) (lf 981870486714056732) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 8412670160794827784246) (lf 105015777091763) (lf 105015777091763)) (node (lf 7047258149) (lf 1117018060370149476) (lf 7047258149) (lf 7047258149)) (node (lf 810733704162213916) (lf 828759099465662500) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 1279038238836817932) (lf 8264952087519248678956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954875284410613892) (lf 119855223881786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056437) (lf 1130511268944838682) (lf 2056437) (lf 2056437)) (lf 1116991672963498036)) (node (node (lf 8412526040113556504708) (lf 981879283881033772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396644407632502292496) (lf 136347898544192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3187075) (lf 16443621486) (lf 3187075) (lf 3187075)) (lf 116553870278663))) (node (node (node (lf 352267) (lf 136348771008632) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 9150593965840568942644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101304989) (lf 9150611997831264501844) (lf 15101304989) (lf 15101304989)) (node (lf 3391835) (lf 7674521155976508391444) (lf 3391835) (lf 3391835))) (node (node (lf 3557007381) (lf 85770363273244) (lf 3557007381) (lf 3557007381)) (node (lf 16711622837) (lf 8486529194683838267446) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 1130511267736879112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771235967004) (lf 882809992917844030) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 4228112411) (lf 94562295431212) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 116553870278720) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 138001058676774) (lf 2007253) (lf 2007253)) (lf 100064014286859)) (node (node (lf 11208532105) (lf 819754092120686644) (lf 11208532105) (lf 11208532105)) (node (lf 14698586323) (lf 1026938369496236104) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7674521149379438624776) (lf 3326223) (lf 3326223)) (lf 136348770959432)))) (node (node (node (node (lf 1597573) (lf 116556688949259) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 954862082686713908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832803989) (lf 126452293746760) (lf 14832803989) (lf 14832803989)) (node (lf 3244331) (lf 104462731952136) (lf 3244331) (lf 3244331))) (node (node (lf 7527046286980775231620) (lf 8412526031313100505116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 100062672142390) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162959) (lf 1035945570495938646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309935) (lf 9932963860) (lf 3309935) (lf 3309935))) (node (node (lf 5838921751) (lf 9150548916650155622428) (lf 5838921751) (lf 5838921751)) (node (lf 1564846) (lf 117653516124218) (lf 1564846) (lf 1564846)) (node (lf 827437) (lf 1103472078591655956) (lf 827437) (lf 827437)) (node (lf 94567328989228) (lf 13556842570) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 2886000675) (lf 963864884029227052) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 1035944469373550656) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929)) (lf 136348770959418))) (node (node (node (lf 4630618117) (lf 119855223881739) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 98963160629300) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711950551) (lf 8412697194487219961932) (lf 16711950551) (lf 16711950551)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803))) (node (node (lf 3288473613) (lf 85766739279900) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1008906378532159542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7181475939) (lf 1026943867457142880) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1035913684658733084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1026937269984591930) (lf 46734412161093) (lf 46734412161093)) (node (lf 17181819056) (lf 1130500273559961622) (lf 17181819056) (lf 17181819056)) (lf 981883684142137396)) (node (node (lf 12148056227) (lf 8043735273822407524396) (lf 12148056227) (lf 12148056227)) (node (lf 7449862223) (lf 123152416636992) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 134702925938750) (lf 2007229) (lf 2007229)) (lf 126450682822667))) (node (node (node (lf 319495) (lf 1117018061242564708) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 954862085505450036) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 8486466160781729382484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391821) (lf 12349177868) (lf 3391821) (lf 3391821))) (node (node (lf 1812127763) (lf 85769021030428) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8412679167994082541622) (lf 101717107859607) (lf 101717107859607)) (node (lf 125909316706469) (lf 1130480481410842632) (lf 125909316706469) (lf 125909316706469)) (node (lf 85771235622940) (lf 111061815083046) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 103914386137229) (lf 810742499382820908) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276964839556) (lf 1117015860944044090) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651)) (lf 100064886734902)) (node (node (lf 10847144907794593103878) (lf 8486511174787770613804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206735) (lf 1035940071326974024) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 1130534362313244752) (lf 3514795) (lf 3514795)) (lf 119855827861576))) (node (node (node (lf 1400971) (lf 774704902110019612) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 9150611980239078457396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265136760400524181660) (lf 1117009263874359380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211615) (lf 84672327663636) (lf 3211615) (lf 3211615))) (node (node (lf 99516339626131) (lf 8265060165114212745244) (lf 99516339626131) (lf 99516339626131)) (node (lf 1414164371814629402) (lf 1035927978309894198) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108016365720846502) (lf 1130517864806744072) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85771236130844) (lf 909834889216999492) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 6375858207) (lf 1008900880973905964) (lf 6375858207) (lf 6375858207)) (node (lf 113813212455107) (lf 125351037042752) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495)) (lf 9060286522)) (node (node (lf 12416589989) (lf 7896026217641687826484) (lf 12416589989) (lf 12416589989)) (node (lf 14430134467) (lf 117656200593480) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 84671522357256) (lf 3162395) (lf 3162395)) (lf 1026932874555457612)))) (node (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 95668988559498) (lf 1026919677798383668) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232641470487) (lf 8265096220299510841420) (lf 52232641470487) (lf 52232641470487)) (node (lf 3375413) (lf 855758702970912776) (lf 3375413) (lf 3375413))) (node (node (lf 1187975) (lf 810733703289798684) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 918834384642506806) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340878) (lf 1008926170412744794) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391859) (lf 7010456384819777716246) (lf 3391859) (lf 3391859))) (node (node (lf 117657878806662) (lf 9150566931048665137180) (lf 117657878806662) (lf 117657878806662)) (node (lf 175926223028272) (lf 136347495497786) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324303) (lf 1103478675661520916) (lf 69826438324303) (lf 69826438324303)) (node (lf 819754097556504628) (lf 14899019870) (lf 819754097556504628) (lf 819754097556504628))) (node (node (lf 15235063971) (lf 94565114118188) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 981902372551442496) (lf 121510062301381) (lf 121510062301381)) (node (lf 25233924200) (lf 2056376) (lf 25233924200) (lf 25233924200)) (lf 9060286528))) (node (node (node (lf 10000343173) (lf 1026943869671735392) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 8043699249423435006004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16644833494) (lf 1008918473831350348) (lf 16644833494) (lf 16644833494)) (node (lf 3522875) (lf 6272586616372495335436) (lf 3522875) (lf 3522875))) (node (node (lf 5435957257) (lf 1008892084880883740) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 100064014434358) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 1035951068054077536) (lf 15369789635) (lf 15369789635)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707))) (node (node (lf 85772310036618) (lf 6715425585324827770924) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 1008923970718318650) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 1130525562327777302) (lf 974947) (lf 974947)) (lf 1026919677798285323)) (node (node (lf 12148121765) (lf 954857686116761644) (lf 12148121765) (lf 12148121765)) (node (lf 14966972619) (lf 125351439925312) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640414) (lf 16845930564) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 136347495432199))) (node (node (node (lf 1122313) (lf 1117019159478976523) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 963869283418030132) (lf 11879702695) (lf 11879702695)) (node (lf 9224362949183415074970) (lf 981901275455766612) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424597) (lf 855760901994168332) (lf 3424597) (lf 3424597))) (node (node (lf 14161191059) (lf 954848888547246108) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155788124324) (lf 1130488177992351752) (lf 134155788124324) (lf 134155788124324)) (node (lf 954848888546885639) (lf 7453340383171314171946) (lf 954848888546885639) (lf 954848888546885639))) (node (node (lf 990895282651873420) (lf 7527091331768779194412) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874249) (lf 125352782102586) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403)) (lf 954863182198259723)) (node (node (lf 12282355879) (lf 1026915280154820652) (lf 12282355879) (lf 12282355879)) (node (lf 15101206673) (lf 1008922871206674504) (lf 15101206673) (lf 15101206673)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217)) (lf 125351037042695))) (node (node (node (lf 80999653353768227677749252) (lf 8043555121041219354652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1035926878798266420) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701911) (lf 8486484176279750525014) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225))) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 112155286831162) (lf 12685058205) (lf 12685058205)) (node (lf 66527500738633) (lf 1130484879725854732) (lf 66527500738633) (lf 66527500738633)) (node (lf 94567328596012) (lf 1507432) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 237585) (lf 94566456180780) (lf 237585) (lf 237585)) (node (lf 8043708269824413548682) (lf 8456306752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 1130500274902138922) (lf 8523800663) (lf 8523800663)) (lf 117653516009483)) (node (node (lf 828759099600830600) (lf 8486322028001467220020) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1744981) (lf 119855223881800) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 91268592222216) (lf 3440925) (lf 3440925)) (lf 1117004865827602443))))))
set_option maxRecDepth 524288 in
private def p26640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c3c68b690c2e351a30dc24d041a1e3c3c8878d16d2088410d8d47044640c46a18cdf03da02f46a28617832e085c30b86150d4e1ae4306861b14033efc185827a90d715fc23f85c2841b409c1068d4d0442173c6918d828c230a3c152431b857e0c6c11085cf1b06366443582230452363c68481fd0c2233aa2e7c0750b9d21ae6cc80750442357c0fd81f719d6363c3088d09044a360c32ac19b043918467de8d39205240aa18dd0250635083681d820c8b9f0874191c0271f61083610683050c2218d435f861f0ac215542e7886b061219541918fbd20710c8e1108d47064601dc500486b841a0c14110886b20663ef46a383231403064410e46558a9e157455682e914460a940d684db2081173e10683050ac2155414985ce8c2315842aa902f060a083417d82930522173e14783231f7a40cc18485cf207a3ef403a85ad0a9e169c2b0855505c2280415b80db0289173e2d6854f0ac2288c55682e905690c8e11085a70b52351c03b821d04360054015819b03420284056824704ba09a41c38d431a8a35246ac8d53045a015c0ea8071076a340430880930cf60e2432a83730646353c1d0853a841b083481a903b207e0c248218d4b206207b40fb8cdf1a8a352402980bd1f7e173c30450439a86352c2a7855d09b62ab4820c2e9144606c45df503f8a9e157457c90411a86410c174903ea08716b42a785610aba0ad481f50419a9607dc6a4831d179940fe54181b109b6333281ad03520770c341838bcca06b3ef418285610aaa40cc1849035207640f60f682e7155940ee7de85610aaa40e61708aaca06f189c32686b50b3940d62a7855d09b6145c5df50338a9e15842ae855515f20b8417381ed09b6145c666502f85f2348e81790271a4540c60fe81fb1a92088c6a14d239a9a33ac7de8d392062342481481251a4540c611482251abe07e46c7502f8b4e409c6a680751f7a34e4816c14501b640ae0938d22a05301d42d380db02a2050a813c317204b09b4811c2611fad4086148830d05ed1af635f86bd1f3d407e6a3850b1aa53d267a48cdea03b274424389caa03715742aa901989e614b2809c3bd015d3fce1e1849c9a2b031c7f94cff9a2a33fc0a48d009a2b05340a58d149a3334640928d308c1f0a3c80941d980ae17ac307809b0a4607627e5c21301363f2c30a50178b4e0e0c1cd8389005e02022f9c055013617cc08c50158bca173e2e7861904f5404e15281a505ed404635f8634a01f138c6e6439b8b4e01e41c18d0b07363712806cf9b0b353f7630a8fdd04f1402e1478f9d9f3a166a804c0c11fc1401e7ef80828bc71ae42f150058196400e023808ea003093c7f04fff8c163ff635c86149fcb015c7f24ffb9f8e14ea7fcc1650296026c0408ff78bca1adc2f04ff5816e08b413c4ff380e600f40474ff18b5a16ac01e803f02c13f1e1dc8fc69fdf0ed46e04fed80ae35d27f5c3bf09413fa60eb8fe78322087a7f2c19703ad3f1e03985a71f8d3ef603a8fbc9fc716a429d4fe1813617942e7861904f13f7e2f18fdd8d72186a7edc079077202ba2f9c5f30d4e17a27ecc06d00de351a2fdc6950bf53f5e2d485369fab068410f4fd384ce0c5a7e8c6b90bf13f3e05083169f9b066c10f4fcb8d72179a7e4c261062d3ee62d3814180ea0502689cfb9029601cc6894fc380ee3f0a7e3c39b07053d5e03c8f568ba7174c3084fc58c22026c2e985ec9f7b169c7de4fc384ce086a7e0c0751f793efe0cb81d49f7b03840a24fbb84ee026c30c86b70bc93ee60a38149029634bc6898045011d3ede050831a9f6b10640854fb39e6216627d8c5a71f5f01d40a24f358aea3cd27bec26d062d18ce29b853d077a14b22ecc5d90c653b1615381a59efa18d20d1c1a3034a15a2751cec51d46138c7614fad880a3eae330859d0baf175c3594fa98bb63e0a7d3c5751f3e176e2ed86bc9f4b0bdc2a4844c9f4715dc27e85989f43198414785d70c4a0a9a7cfc5750b853dbe7b786349f3b0a9c7cdc6ab0c431aec3104f998d5616727c9c5711f25175635685d50c920c7a2edc5db0d5216721e6c5cf0cb20f327cbc3e508093e2e7c589d49f2b160c2104f93852e0ada7c8c0ad093d3e3e07582a69f1b15ac2e385a49f1706344c64f898a920a9a7c3c5750b393e160ce802c8c8b176c3224f838b02170a314c6bf0c513e06253865d0d7619fa7bfc6bd1efb1afc30f4f7b851a0a9a7bcc4670b753dde08b82c88d431a842a54f758bfe197e357865e9ee719cc342863c9ee3196c336c6bf0cd93dbe35f86a89edb175431682c89ed7108432d86658d7e1992311c6af0c453da60138029098d3d9e2c38f65822e108a7b1c26504311a0625386ad0d5e1a0226cc56d09b13d862c0830b058d3d7e1f284029ebb004c014834e9eb70abc06e81049eb3029c055802c833b06740cf85689eaf0efc1c34f558a6a14f41318f53878602ba7a8c46d07490f3e1d683ce9e9f01640334f4d81b2041a7a5c46d07513d2667a844719f13d1e2b881c709bd3d0603c83271e813d1602c8f43819e019a7a0c39707720dfa79fc1cd037a00b279ec475060216ea79dc4750b751a1e35d86869e7311b42dd4f3786d6114279ac59b1e671704798c6a91e5f1afc35e4f2d8af21672795c57b0b393ca61f883f300593c9e148830705e93c960d0826503d13c8e23d83e90895) (q (ReplayFast.packedGroup 6 0x91e1238640817b01e42d380bc8c830c5c6d742478c6a41b405882f31ba216a418882470a750c461dc901a848f16f42d3879900f216ac1238383070e02bc80d832701920ea2123c5a9077214d205ec3b901a241dc1c340b18c6a02f4058902f20d6360a058c0bd1b0a02c41338dae8163361431a906d0162091c18b8dba848f169c03c821f00560e141c483870772086c110903b02e201b402985a90136179435b85e120f502f68368d0f015a091c0548d8504ba0c4405e80bf20e23f1c6ca43118c6a15542d3906d00f20e1c0148383207605c403680530abe026c2f586950c8237442de8fe3078e405c18882bf07b22d6423d8b45023a10c280bc06d00a6026c2f286b70bc201e409890169a1f41b4058905920f902c603c80b1017a02cc05f905f043e007405783b91b2a08d4687507d8c6a0c146dd85a720da01e481d817100da014c2d4809b0bca1adc2f08d850436087c110802b070e0e141dc838920f714ec11a8d0b20e700bc041506b9f923f5a834d06b04211bfe143853c8c6b372437f8635015a029422390690b4e37041c1839707b241ec6df835d1b9941c605e80b31a0d1bfe31a826b04c6091c05680a5088e05c4834806d0b4e1bfc8388383070e0e241938dc502e201b402980bf075e026c6df85e506b60f32838c0531ba6364c6bb80bf075e065c04d85e50bce1adc35c86190c2a09e4835c513042d1bfe31a82691b0918d622386ff0c6a0ef4838901b8b4e406a31ac5ab0b4e41ac83980790c6941ee590847d163141ce37f9072a0f316a429e506b888e0f046e046ff888e41a42d3907b077a14c48378d850dfe406e03c8387003e41aa37fc3bd0a6241bc83c86ff015e017480d46ff9b2616b437f506f80ee087c00e906ea0f716ac2d3906d00f20f0431ac63507051bfe0398d0d0482089437f50799b26361c2d680cb20eb34341209055844a4152835c5a700f241ac1c1506f8b5a01dc10d821f015e066c833506d888e3702834cdc920d241bc83683bd0b4e41d403c8383070e0f7483bc01f015d41d68349073888e41c618b8db0a0db41a4836906f84da36ba836d06d00f2169c1e083830b5618d61c383270752007c05780c90c6941b683484471efa36c216dc2db09e541ae1ee80aea0d3111c1798d8520ca3702833c0cb0489419603b8269043e00ac2d383c1070d418e1de855d0aaa01dc1328269203141866c885311b89417e6c58d051b12111c7e38d868bdf17bc04d400b8a160024005505d9a7e111c69e505ba0b2094c6d75059a05e361280fc5a90a69356604d85e50d6e17740314373883211021b7c1491a390856106901f1ab1002e10a851906e5002612982f30012002c09d836f042d3fbe7f78dd0a0af179404d5055863a0bcc4b75053a08209346c14d5f81363f842f286b70c3240f46c182231abd405604d831d202941461798b469b7736ec12c825b1ae136ee6be82571b753f167e281d6a09f142c6c1469f8d761a7c2a5504d850a086a825c19705e6088410850398b4e40e4183830b169d41262d38aa517620c345825047895236ca822c4e10a5935a66c682311ad1410e0378d84a083094c1248d8ea07f40bc6c28d911b5e094c05e903d863a09ea81dc3b71ba140e62d38ae506122a3a7e6c0771f9940d6131852c8463066c118423580e608d410d4ff79fee026a819c6b90bce026a818c2630a6940be03b8264846301dc118821ca0570bcc108500387d211ec2264fe79f62036c0b14fd586120c7a6aec6c11a9f1aec31b4d4980e6032411c900284cb0684132821e9a87350c52980f11135350e07780f3121134e6009803d02c6050a691c3e71f59175e2eb86609a1315d42cd4d018d8219be35d866e8d5b1abc35645ed8bda026a32ecd4d1f7a34e232ac6bb0cb9153e09282a686370a3c153420d841a0c6c8138d510a9e36ba31ac5a9015e032c29e454f9f7a153c3c886550b5a15842aa82e705c2077c7ea81ed047a185a2a7c6550b5a15842aa86170c360b9c17081df1faa153a30dc6350c362da230bc61712f91e4631a8b0c8cab16b403b807304821c5a322c0571f7e07547f38d468a9f07b411e431b841a409c142854f1a9a0c6c30bc9eb0612263a2a7c31b0ac215547de861703e20b9c2a78635a0762be41848aac8a9f15742a7861703ee136c7de85610aaa07c41738d5f1b72191431a84cf15e118d618d8271052218d417b4645850a263a31ac31f0c67191431a46179f7a15842aa82e10636185c5568bcd061a366230bc5610aaa0b8418d8d9906120c1c57c431b850a25f2106d0270c2e08345b4854f0aba0c6c6a68d4b03ee350c26d8b5b0362283c1748b0d0c370c2c54b431b96d215842aa8fbd0c363ef45b485610aaa07c41738a97161a0c2c18d4617841a2da42a785610aba155481386171f7a19543198d8f161a0c2c54b82e705d207b45078d5d09b606c45ad46338c662c323c6cf9b054918ce32a8fbd16d215842aa85a90f1a0c2c54b82e703c6077c319478d8442173c7de8d391b06088c1128d5f1a1207ec814902b19d519567de8b690ac2155430dc2e1161a2a5c1858d988c2f352c6a4820d204e35343c88b690442169c30d80a1015a185c6a18223045a351c680821d04d200546ac80930b7a355c24e85a907b214ea30bc20d204e35243c8822103da07ec66f80bd0caa35146a68d49049a) (ReplayFast.packedGroup 6 0x1c108822520f20ef405780cb1a150026004813980063f5a004c16500060024820827b1b5e01b4029809b0bce1ae430a85f906e200cc2d382f3169e1e1409d8139000e051c1088221044a088c2488053013617a4353860d0bca1adc30c8a0084f70c440b2806d00a6000c0049041013617a4353860d0bca1adc30c8371006635e46d98fbf057e40e413d400986220024001864106d2360a320c16506e201b4029824d2029124668190051ab50dc60018d9086df0bcc1608a8e86230f1c83c800384e2000c188836f20c208d681d82351b910dbe1d585a7075a36fc24e8d6d1b810c467e483110006097c817805d04e200cc10b906106e212441b7864086e336cc6e880d1017a0dc4057436f8b4e0dba320c5a71b1a360c6c485bd01a220e40574217842e36143208daf1b92169c17985bd169d19060048dd086df0bcc5a787850b7a02bc0688dd686cf0f0c1de8dd4862305947e4836f000601b4029905b0136179435b86190cb20c441b384911b5d0dc61b88db0892340bc01985a71b9212746e88d6d1b0a0bcc5a583cf8a1637021b3c3cf1b910c4603680530006416c04d85e50d6e196418883671b5d0c46252831086cf17ac34a867908f200cc248836686df3f241b743cb8b4e2d3c5a3847f16790dbe43a8003205e00cc2d383c11b5e36141b78dc0870705bc0b88db480073f24001437584a23efa1b8c5a700ee413c4184003800636ba11ac5a707560f2a001c2350006085c2d383ca846b35a411a879886df0bcc2848b4a846b000c004c3bd1b89000e6d7800307560ec41238dd08007002400182471b76169c250841d046a35d20c8c0790705000e00483c31b7635d4036816f00a6026c2f386b90ca618542f286b70bc20efc05680a7006606446e0836f06ea0dc428580030c8100260048dae9b7f0ebc6e44009801235a601982471ad112462de84a5092135a62d38dc91ba216f45a7883505e6361412e80770436358e14380ae801336bc0298033001221d61e3901e8f3302b405380330b4e37246e885bd169e0bcc8268d84801305bc1d580ad014e01b41e08dc11aea095c04d85e50bce1adc35c85e10bf21854329836f06e2000c00486419b0a04bc10d8d0b0442020a1b7c2570146029c036838907160e346df8d0b025e01246c2904b01250d9e1e385a90b5612c401985a71bb21e642529050816302ac08f816f015a029c036802701a6036410f813b026e0bcc1b740338066169c0588367079712742548dc4806700cc1e5887504d619021e5c3cb10eb41ac43a43cb86ce091c1e54875806636ba309c4a90a7917762d3839b80f20e1a1b3c0b107860eec80f4033817600ca10bc3bb1b8901fe02e825f015d002e2fc86150ca6002a019c0b10b5a169c03f820b04a60bcc10b8079077e0e0c24e8367006635b46c883cb0736358c6b4807b044a374428f824112fd0f2e2d483c70a7900ce03c85a701620efc1c383271b7e1274105806d025a16b42d58d750796091c6c88033073601ec112824102be052c43a4033832e00cc029835b00c6177435b861320d10f2e03c85a7077e0e0c6e883b107b237121b3c5a70162085c1df849d094601e41c3832707060e2403f825302de01b4029809b0bca1adc2f086591b7e00cc1b38d751ada36441e5839b044a020a1e5c35b079535b603c85a7070e0c9c00f838304be02f405780c91e950d9e10b85a701620efc250841d00fe094c11ac235085a34ea10bcdc1016201fc10b85a70756127417983b5075a0d9c1b68b2d1ac60f646eb4d63a0c209c46b14d699b220c745864d638b520f461ec853c842f01fc129816f00da014c04d85e70d7217e430a8653042e002c6e0421780fe094c036816f00a6026c2f286b70cb2186418280b1032237441e782171b810f3e2d3849d094640fc188c27120c20f441af8dcc842f169c0588191093a128c03f825300da05bc029809b0bd21a9c30685e70d7218542f286b70cb20bcc6ba8197042e0dac1e78dc507b22cc457f830b1f7d08d60b7806d046906461e18dd080170bcc129816f00da002a03fc16f016201b42d3807f00f20efc1c18387071200ac19381911b0a419410f821d04ba08846e88d911b7e0ec4019839b200e35b20c8c5a7077e01e41c3801f00560c140298d8504ca419410f8dbb04ba026c6e881911ae901fe05883111fde41646b4825b02de361403f816f00da35d412d80530136358c054819180ee17a4353860d0bca1adc30c825b00a636446b68221043a009c0c881d5057e0b0408e8d3a9adb096c13c4d6380ee086c11085e50d6e186412d82791b2101fe03b806d00a6026c12e8231025e086c10f8221032237042f386b90ba2179435b85e100da014c6b18d0b006201fa6b4c0b106223742687c4a909391e662f486a70c1a363403b82651afa0c146dd80531ad209740c9821f03aa007401382bf058204746a04311a0b209bc2f983110c6b37046c283ad20c637122f9c24d04ae35b2188c3c302de01b4029809b0bd21a9c3068d85062209a482243698b5209a4837853c8623014c6ba8d8500ee09a47f4426f8786091e2ae855504c6406211ac0d7058217ca058c0b11b9104be12e823480ff41cc03f8369025e0032058c63520da02c4123825f1fad091e12383111fc5091e2d480bd0a6902c631a80b1048e09bc8118dae84df082c182828104dd))) (q (q (ReplayFast.packedGroup 6 0x19e42f486a70c1a111c28d85a90b56169c6d984b1042e12945d48b471942123c2bf85c10d821aec31b850905ea3c9c14981d48067001c0198fd68173015c0eb4033806609a403b821b0442001c2f9816f00da02e46bb8d9300ae0c7406081391f7502e600380330b5a01dc134821b043e066c122801d044217cc0b7806d000604e405c83c3015e031c05d8ce6817317cc0b7806d017202ec06380bd015d02ee0018ce30182015c18e8fba8173000c2d585a70b52339c6cb80c7088e02bc1de84b11b2a12945d48b4706123282019c0070066000c67a807f018e00f40018f4f19e901fe6c38d930b5a41d2019c07f0066169c1de8d0e816317ac04d4033800e00cc058803d1e8902c62d685ab0482057c05882f301720c4422390551a2102e62d38d071b2e052c22388bc8163169c6bf8d051b16052c18e8447119d00ce00185a719ca339c7a4803280ff001c83c400b8006002a003c007000604ea003cdaf0162001c03b825d043e00742b0855501720b9c03f81351b8216ac09783a506d215542ae84f71ba202ec10881fd1add02ee097818b0b4e02ec571418b9b8a342c1c68ac90a3a2b2a05dcaf506d62b1a03fcdc10162155405c856105ce02ec2aa855d09ee35d42d3807f15c6403c6e8407f888e3764807807e826b03441dd80ae8173001c03b825d043e062c1b440b19aa236bc03681350a62001c03b825d0436088410f812f0462082c7f686350172062c6e0826f0aaa158417380b11b9102e600180b919e9062e013801d0ac215540c540b98006338c67b8ce119ae095c01a838d017208567fb8082800f001c09a821502de36ba09ac1351a9a09bc1b8413584de0e0a05dc235088e41741608d7a800f000c003800b826a33aa003cdc11b0a002c10a85610aaa001c17380ba848f228418588b481770bcc05d82111afa142c30d8b0c84230b0469d40bb952e142c6e8407f8a062bd2005c00b079e354a005c0071b0a15842aa82e700fe3f64137800b017604d60fe8d98817709bc123853105e6157c2aa84311fda16ac2d484b1026a02ec6e041358b4e2a3c1e58d7b058234fa05dc3ab088e41746bd836701ae0b040618a910136179c35c85f9030604d2005c5610aaa0b9c00185a719c633746758f4906dd001e05d8007042a002c10842179b6a16ac2d385a9096236cc2528c9e842336bc6e085a7042210b4250421185e637442858b690b7a3722005cdc1000e3f6405d8369042e0eec03f8daf1b8a0bcc7f683ab00160eac051805b0ac215546be81970186026c2f386b90bf2185410882211a2604d4069818b83160472005c0c32066002a10bc3c5078e37046e48447042d0da60018cf2831707f416f40078a6201fc0c58d550186001c123418b848e14c405d807f0786001c1b483870316030c1b343878186374a0c5c2f30b5216ac25885a7088e062c5a34369818636ca05dc00319ca07f46c0407f80fe094c1288d7080ff28046c140079fda0f0c1d585311fb2000c04d807f000e02ec09dccdf03fa352a05dc3c31b5e0afc00182351e9207f46d084471b45001e1d58fed013617a4353860d014e098c00386451a89001e1d58fed013617a4353860d078615842aa800705be3efc6b88d771af602c62238234800f0eac7f6809b0bd21a9c30685e70d7217e41e1800301620bcc00381fd03aa338a003c007032e04ec6bb84471af502c600181fd19d501fe2f586950cf2179c35c85f90756360c6c38d471b12362c22384a5091e107405840038006409418b8003800619742d3807f00f2000c3cc407f86d201fc81788750b4e01d40a280db1f7a194c1b4807f205e21d42d38075028a036c7de8003041a40bc1e6407f82d234bc2d38075028a036c7de865306d236ec03f8d2f00ea3ef42d38145004e036c1c3865901760ecc1da83ad0922375a05dc5cf0b4e01d40a280db01763ef459e80710bc92cf669b81271a4119662d38075028a036c7de8b3d1a4d0f3632c83cd0a16340a32ccd291a81179611080531fc10e1e0568d5686d301fc1c3836900ea3ef42d3865886d3000c6a9800306d20f3e6a3850904190e1e03f80bd877a41e203fc0bd0006169c03f8079070e3544014814480ff01fc05e8003041a169c69780751f7a05142f280db04ba349c1e78d87167b169c03a814501b63ef4001820d0a162cf2697c0031aa117962d685ab0b4e179243ac003042902f60018875015a029c03f85a71aa23ef40a2802701b6087c69780bd1b89355e10f8d2e90eb01fc43a4d2f8006083459e8d270a16194a694c50b1a69349e6a08d03824e34ba329c6531a792cf61e68d349403095c6b5465d8cba35342d380752059179603a8fb9028a006c06d85e5015d01fe50080030b5a16ac2d38b3d1aa201d47dc814500fe036c2f24b3d848e280605380030b4e1e666a88fbd0cb3051469d80db024e349a329c1271a5117960648162879b049c68e437182e605dc69f8fbd1aad09ee04d83cd0bc9000e05d800280130a04057400380063f5c7be800880670bcc13d40099b5e00241b882f300660c462d3827b863a2c1211ad03920910026004831104f608d2320c31d209112462d38d0f1bb109ee00480031b0a04e61d583688013000c7eb8f7d02720594036805306e2000c004902f20a6026c2f386b90c2a17e482c8daf04d60174001803300da169c17987850276) (ReplayFast.packedGroup 6 0x1fe42af856d0e2616ea2afc06d00e2169c2af882d068a2cf2389ccf90d56353c56387128fcf0fbc1b645f986120be22afc06d00e2157c2d3836d193d0e5666b871300e233e4355866f00da1d0c2fc8395101e1e6441684670caa353c0378ac703061ba40468ce319dd0e56431806d00e201ac670844f105a11941b68333068a1f9c3fc83c9072934be1a2836c9a53164c2184d278b260b82690c28d06160b2268ec563078a13640278329069d346614b82b89a270d141b74d118c72188c18d4d0f88f20ed267ec5cb0b751d0e075874319fa203a685c67f094d1d0e075806d00d61d0c374814f0bfe1ab467c474381d6218c2ba81010e861674355862106361e2a683c4c10059340e2d98534889f11f42274ce180da01c41f183ef19c133fe2a482fa99fb01b40378cf90d56353c32a840519c715246714cf99f0e218a67bc0ff06d933d626084bf005933ce1e384a699df1014075816299d70fbc1c14ce98ada16ea563c06d00de0bf45634ce787b214d2672c27f1ac5338e17d878a99c311444164cdf82020aea66ec0f5029d336e036807108c611ac64f4cd78ff2216e288885a993f20b459ec799101d214e429850f10b52b8e18087138e26144c42d4ac78f161d0c500c28f05f5228631c88758d5a16723ccc3e708a11afe2dc83a28d77119c1c346b98092024235bc19107360c9c7a546af88de058a01ec03d01211a9e070811c8d4b12641fa83828d47038409f46a181ce04fa34ec42907051a6e2b4819d005a12fc0e7469987ea118c24983828d2f0eec24f469588861282349c4c70ad11a3e23985ba8d130bfc15a468588da0e8a341c32b069d19ee085847302bd19e62ab83668beb0a5c15a45d38bea174c1ba467380b602ba299c5330b7519ae05683e08cd30c041214661820e043c06e82b48cbb013c1a7415980b6056232cc32b06a5195e1368f528ca70a3c17a4651854a1884323831e8c9f00ac1a8464d804e073a325c0f7036e00b2322c42d0245190e2b8856b05e118b6124862c8c83173422e445f8bb2117a31fc0cb0742024a195c32b065215a231bc6290c3d18d61248223032a18b67ee821285cb174425342dd85ba156c172421580d60852313c0571f89076612c81d88c3702d47fc4617807e3d3a30ac06f20551836126903c80c7014c03141d580ae0752041c06b0105084e0378212826f01b409b411980aa0462040c06b0101182635786a08c0f1abc33446038d5e193a300c6af0c5917e635d86568bef1a9c30345f38d6e415a22cc6b708b117ae326864a8bd3193431f45e78c9a189a2f2c64d0c05174634286828b9f1a1433945cd8d0a19aa2d2c6850cc1152e34286008a071a6c34944f78d361a2226fc69b0ca1116e35f845a89bb190c34c44db8c861a3a248c67b0d2d118634a8678801b1ae4006445f8d4a152a22ec6a30a95116e34e854a801b174400644598b9a003220dc267043d0dd602b8374879f186c3c843cd80ee3d8a1e5c04b1eb50dfe03c837e812f01cc04b409380e6024a1e2c56d09b50ae62b882b8857715c415d438180f20e021c2c079070907a602e81e8843f01dc10f421980ee086210dc0770435087603b821c876b169c22d43ad8b4e11721c3c5a708bd0e0e2d384588247016c091409180e60242047c073011d025603980948243016c090411f80b6047a1b8c56d09bd0dbe2b684dc86db15bc20d42b78ae20ada15ec57105790ad62b882b486cf15ac2d2413f80ea04fa0a1c07502850c762d3846086230d9403f427780ba3c92137c00319f109960018cf4842f000c677421180063392106c00319c507ce0018ce083af000c66e418b8006335a0b9c00319bd05be0018cea82b7000c67e415984da404a0a2c0d9023904ee2e5853c8273056c2dc8158826b052c0a48e3a823b016c08e40bb807a031c7a7409b893a127c1fa845e80ff3f2400340678d6e17da003c00700fe04bc04d805900ea16b42d585a71f72051406d8163018e019a03fc007017601fc0018cf503ea35dc0fd8d65032636c42f98fbd1a7a015416081d50c121adc30c85610aaa0b9c6c9812d041a030418e8a8504ee083c11085cf1b0d01fe09a81f503f636bc7de85610aaa0b9c038812d041a08d41b68fbd00fe17cc09c85a700ea051406d81730be63ef403f813b01820c747dd82210b9e049468c82231a3904ee0928d2082733ef469b8d3102d2030418e8fbb0442088c2e78d34826b01c4096820d1f7a01d400185610aaa33ac6738cdd049a01540b980c1026a0c742e7826504420b9c7dd836d0c8104d67de800319ba04d40928cda826b000c6728ce70b5a40a466b8241044a142430b412f800633a205dc00706d203347a7809b807e01d42d685ab0b4e34e203fc05500ae34ca003c003000e01fc66f81f51a9501fe03f8007000633ac0fa8d9880ff026c003902f000602ec67a807f007a01747a190788177001c1b4902f00ba02ec6c282f31e8616ac2d3803f007a3fc40218cff074e22f4461836b117102ee83c809b800e07cc1b44007800e3542019c0431e89001e01980071b623f5c6cc8d7101360f0c83c83c7017502f6134852c8177169c823849c813705940018ceb00b201b46da83b30136033c05d807704d2087c00a80668177000c6758d8f0182015c12581fb1abd026e0b2806d1b1e030402b824b1b6a0ecc04d85eb0d2a)) (q (ReplayFast.packedGroup 6 0xc137883b00b2007c00783691c4a389c2558ebb06b239cc7104ebb80060164714400384de016c001835b1d7e016c2548848800720ec001826e9d2b40dc18d4e73883239ca73ac01f001e39ce80a834e8007000c02d801f0036003c3da841906a60d3c08581070ada39d4255884982523b023dac05b1d7509be41d900504de37c44248059087e38a427e87b49cdf1aac3108f7a907720ec7498059108337841af8e96907709bc74a80ab1d2e12a46f8884909fa13fc420883b1fee127a3dac4ff10823fdc41d426f8946403c7de84a304de37c48078e6f00ba01647128e0d088210fc20b90191ce61ed22e9c05d00b237fc02d8ded0152006c007801d05620414178830102a60afc10c8df71c06174c08c501980b2128c7128441082e10fc02e80591bfe38a473984e31c551ed6278818d0f6939ce2b780ab0152017402c801b001e0074298852f0b760ac408283011f8e164c10181cf1ce614b280bc4bd0789405600d800f0216041c2b88e74a01f3fbc802cfbf06ba37c402d90049f7f016c7df50078c420aaa7f7c05b1ff113d61a2844089e313d42ab84f09d5304a4754415782ae023a775c533040d3b6e76d82251dd539160a681491c89175e2eb8f5e9cdf3fbc1ad8df100b639bc802c3731d7704a475d4e6f9cde3fba7fcc1291cd934be1f684711a5d3fde2c78e729fe315d42df4fef9be2016402d8ded1c520d647108373024a37827f6c08d07513fa61848f9e9fc7006c7d74fc785620bc2137c0ab00b2169c24e826e9f8b18841524fbb9b16167a7d4cfbb1c1937c66f88fa9086a3a9400d800f1f8a3f1c0928fbd02160bbc7eec0591c193f661768f3a9f533a946f880ab093e3ea27e3c05b00b237b27e2c05b06be3efe0948ec29d133ef41ad8e889f7b01646f04f7780b601647bb4fbb86b63bd27d4c0591e3e3d261af8e268ca30a343284f45860a0b9a6f8c0ab00b601646f8849f086a3d147a48f751eef3db46ef805b00b237ae0928dea9eeb006c007810705fe042a7b6c129025639a27a4c0ab1be2127c21a8f451e923db4737c05b1cdd3db67a480591eb637827b1c7b5031a21027adc05b00b23d4e0928dec9bdf37bc0928de49e93006c00782b102153d16055849d093e10ac2b58f8d0b463d147a4805b1d7f04a475f4f4980b238927a2c5a70156027c7bc83e09be30164713812900b63b026f3cdf1024a379a7a1c5891f190b9617286c49e7702a402e805b062e0b72792c30b1f063b7e18f8ed58bd61b1a416c30110593b4631082a69d4b1f6c0c6879e9cdf04a40958e6c903304a40958e6e8f4b20640c687a49ceb0bfc79d4e7380ba397e25e84f29c9f03cc7cb4e3f88d2058a08cc16d01ae046271bc05502ea17b271ac3f71c670cbc2b44dd988ce0de43524d7f9afe149a6ebc153021d37561e0832f0701374e09682f69ba3374407780f31209374644b80f1149d37362bb85989b930fb46e2c5930ad135be2a085431add370623784b09b7f0fd42184dbb897a13623a1c3c509b2013c3a14db5853603ec15d4db388fa112a6d8c301011a09026d7c07300ee072c1214da38e36368628988669b2f145c42b4d95845a393a6abc0eb08091b2e6ab86ca9b2716241b34d91814e01e403a8559093e0c726bcc46d1af1117622e85a50805363e23a83a48ffb14643fe4d8d838e0f126c5c6ab0c420c6a383cd850e0d36260798d87a06e0a9a6c2c5110e2d360e0e1823e9b030a3407782a69aff12442f64d7d9cbe08a47684d7b8d5618843084d7980f201cc1ec83a49abf357c0a58d5f00e601dc0a48e328ffb144c3fe4d7787ce10126b2c07900ea11946b2472f9aee03c4077872e9aef1b3c07986e09aeb161c7bb4d71841e0dac76f8ea505823b526b7c4051adb0a9c6b5c5e70cc519ee0398021002201d433d81389ad301cc03b82409acb0fbc1c34d6380e601dc1214d3985fa34e26afc07300ee01d471f814d1ce5356e6ad877106121d6a6adc307061a1f226abc5130ddd35166a286fa8df31be428987489a7306fc1214d379a6e34e26a5c57b1a9535566a7862a9aa73db43614d479a8e0b226a5c2c90b3a351e2ec86b49a8b144c3b44d4180f201d469fc3f5070d34f631b82c89a77008408e46098c121b0a69cce75029a390a69bc149029638d269ac47d0f0934ce02480929a6314fc2a28420834f069c0d4856888b3015c0c984589a03119c3744cf98afa1702671c0411e9d1af635e86a899c30e341c58e36859b340422642c5858a150c1664cdb8096042a66bc5c90b75327e03b8267015d2cf60738fae95c7130c563c5910ad1218e14b82ff056d217e064809290b7188c3244843861a3ea2416c475011a058a40dcf2f0b7d197e32f86c2901f06fc15a47b788d616ea3c5c5751a451ba61fa83b4821f036c09f4109821e004c08443958f6e203c3c586e9072a217c036806b105a210c21b881b01e20f940a78f75080920b63c581830dd11ede3c586e9072a217c21c818310851e2e42d882d0f6e0e5442f886300da01c40c68843086e10e440d880f0afe121c3cc85cf0d8a170c184878a90b72b8c23485a7072a217c429c56b10a50d5e0468244869b0d3400b835690a7171c2dd47f98196024a3a1c327069d1c4e2ab83c4872b0e544294453890e114a2afc65508050e561ca88430b961d0c67c86ab0cde0e544218cdb10b6) (ReplayFast.packedGroup 6 0x40de1f290371ef543464ab85131505433e4a185131445433625e90998b224262865c8830a2e24ba864c1b120eb41d479550c78a262632440c50f0a262202862c5c7217d430e6b68e4ea1830f64258495592a2255428b8a7480130a2400450bf8b1a0bb41b349518a1e144c4a850bd9292144c52950bb9212144c43e50b98a3614ea85bc513216b144443d50b3836242c614682a49c670cb471950af8a22144c4d950ad8b8e14d2855c1ad202d42960d882aa988f144c288894693bf0f0405749b1a14a277c28b85151361277e4ef8519188d42a628c88faa14f27a428c8c50a14b144428785131359428e4aa8519148942860238090a11f0a34847509d8a22427284fc3b71fc142762878c20a13703d481d509983c613ca81dcd6f207541ee142907aa12f421466550958a22143c6245093865e131a848c0f51ade41ba847c1ad054942368228380a1170ee41c050899486144453a4f899f121022843c2850a79421628a8c50a10714445c2507fa0fe29d428a8a44a103143c28888f8a0ff14442878a42a0fb0f04296507b838608f283ccd4906e141de2878cb88fb7000c3ed5075851a1e32839c26d0a7541c609888e6a0df40942ce506d81f200b2835cf9b0b3d41a60c188d2a0c70e6c1ea83a899ef11c41a38cf690eb15d443a506181b6041282fc0030fd91e7e001879e8fd7000c3f5505d804e00a410f80ad0735342e3378d0aa0b704b450050598052005c0854dcd811a0c04677ccef0b3d29fe6e68a7ea0af15d482a4cd78ad6335a82ac0f31a45414e2878ca8a0a30a14122504f8b020c2c2e0504d81d604b40b0504b865e0e6a677c4750d561954677502b87b2172c81541a5834a194a824c3091a123dbc3294f739ee61e62823c31b1f36342281fc3c104d240fa822c32f064e1362820c1a903360f1281fc21f00560e6a81ecf7f0b8140ee2ce90398d563bee31086551df540de6b58404a0671e342cf502d897a1624276502b850a14ea812d0070d553dc680284089b670f9c6d98f71080532162438c84a0470fe408d8d28a03f143c5ca501b8a1e2eca80cc50f14d13eb61f28faca02b28040d28610a01f12e428e850c9ff30c245ae4ff786763d7a7d6c5791f5939be7378f2a914315d44504fef83860dba307c3090c1d1c9e00187269fdb070c1b84fe583860f127eec1c304893f1e00186d89f7f401420547d180061f427d9c50f17313dd62878bf29ec7028410f8027027d3d6e630850f18c93c56534850f14d93c4e6ae85c09df73e242024eeb8fd6143c3f04ec98a1e287a421c5811085192e0e2864a9b93033c30b4083878e055a01ac035010518562b78dc888a70fa4229425384a61852306c0c10c1939d623a8fec9b23162c6c84dbd86163e0a6a8c06d1aa136be17e8dae9b0b14646c24cd9808e073a403c19107020fbc193836c8f6b01b40378a008f4b1594279461b8b0615e42bf8cd2818f28cc5f080f511cd00f6063803c8bc70fbc1da45e18ad20cac2edc4c500590f362ba8fb30b7d06860d083cc8ba70efc22b849c8b4711bc1808cfc833306640f4455f8092023a2a8c1690d7912be2b7856b08811216238836c866b15442a6843085630f9c201426f87ce157a0eac5db0b7d055e403835b06ba3c7205ac1f7078902061ae8dbc80a3119c1d2400380a204ac0014067895a0cd202cc2c1095501467ad8002806f136400ec56306d9000e05580a9013e017402d805900a2006c007801d000609bc3da81d5095e0f841c485e319b20da47108ded1bfe37840ba85d3083a10fc21d85a3082e16ec15881571ce604146ed814702a601ac05a8037010208646fb85e11c06035c0338251026e121430d45d380b238a402e8dff0ba614bc71584e31ce9174e02c8369202a105c2dd85d3086a1e9273ac05d09e23d8a6f2c47107da0db22f1c7b51fb912be13787b500b2388471283591c5107563da80591c1a3b243da826f00b233646f28e211bc207547144335895e16ea0eac05906d20d6471284af03aa376c2dd81579ce6055a0eac05906b23894257805b1bda0da40548051003a01ac05a80370b760ac47ba8e731cea10e40a381531f8e08646fb82bf1c06035c128819703aa182c2f1800d066a0202744c05d0b1e13ca6f2c01b001e12b4235846f020e01647448de499b3016400d800f0ae215bc0858cd89d931ed402e80591bfd39d600d800f020939c60948eaa8f6b1ed41ae8fbe810708b404148418b9612c2403cf1306be3c523dac26f0f691cce0948e7086231954203426f80b2201c13788411d2509be02c836904de007c0078419069e0c442e587329baf083c793480780b20da46eb84af100e106473a480780b2201a75fcff91bc1375e137805906d202ac04f83e10e66201e7f78de08e670dcc2d1831084df09bc199800300ba016400f800f025e3afc7f28ff7069e0d4c1cb8e810e66375c775473380b23bec23c805d1d920eb42238807040a06b40e3840b0e66401633185e705553fde20c8e809fcb01647dece0d1dfa0d7c77f4ebf80b204bc2d884151cea3a0275dc0ab0152007c2ee8317000d39ce00d800f05fa0c040824627832e189a6c5cd8b1f4520ee1288fe48d7b1af46844157813e003c0ab44ab8626385a10ac035042909be00f800f0ade15b41a9400384de016400184ab0952389a188c4192029099618882648957)))) (q (q (q (ReplayFast.packedGroup 6 0x2cb2906cf870d523cbc355862124160c243088f9f129e11f44a6520b92fa14444b952098446194a903c5190a262e228ffc6ab0c4247fa76cc07500593b362d981629b2b3b646ca8ecca3e7477429c51b180f247ca885cd1d2362442c84652018b4e4802902c30b06122562901c30905ed48068ec8dc4a3ff25bc3088942a3fb0c1c50151a7827a469a12ec25d043537161fa8dc4a3f7026c1d651f9a27247de8ee8536a3eb013c26c4fe79fce057a8f9c32700590dbe1c284bf064e0dba742c4a51d0947c62ee8006a3df353c34f844505ed3c062de8f00a3db0f643fc5145a28a0e1a8f5c26d0a5947a62c08d2095f72dac1838afaa3cf11a41fe813d23ca45441c351e588d246c41da8381027a3d628edd0b10c6e348289cc53d23b614da6a3c5751a8e3e1a547c20f235d0b362ce86a91e5e4794547913905994796110913c97b730642888bdaa39f16448ec8568a37346e48e74a8786122a1a8f1c3ef236103960728568a3c30f142b284bf09820aec8efc0f700590a6614c829b005936d617f83431b69476614e91d88c7f012431f51dd8142028c29651db877a0f828ecc29f0059475e1dd83e0a3ab172c67e91d38a6e47467be80069e6715d479951cd893e0f0c1dd853883ab15d40ea4db5820236d2820d041239a14e28e7cb0f061a2aba8e6c66b043d472e18b82dea39304f41c34db59b6a0aec14c802ca38f09a4820821ea38b164c1fc829f0ad13e561f484871f2944e62e085bf061a44e2547c5c1151e16fa67ec46f19f92a3e8278309152211f454751c3811a363a8e0c30906162a328dfc30905e946f6704812b1cfd46ee580830d154146e61858309153146de30086c2859b2a8c1668aa499af11bc66b40dd81ba037c2b451b58b1213ca8d9c475074d46c62348382a35f184418481a4a35b0a3c1468a9087932bf45828aff07922c0289cd139160d46ae6bd8d08a2a7454c429846906fd46a650e8a131436285450b847d0791469e1fe83b4a34b15dc64b51a393e20c3450251a1810a09027a8cf510d6e0ddc7ab518d80424632894c58f09dd112e2c383e906d6121c7b291290895467e5b881171539467655681171745466e0018704a333279c0d88a7ca32f081c6718200822315fc0884f65890e3d928cac4791b81464e8c382b4a3230c2c18f518f87ce0f945cf4f6587d23d921edc33d07b54636008810b22850b362bf848707d20b342df43db86762f6a1e9c3db07a602ba51fc515147d452e27f8a129e8b163c2b485db8986176a211c4c5229504463328f2f07d2121c21185c302223d128c5c33f06d9030e061827aa31321ac43ac8750d85461e0db81c5005946162898bbea00327842898cca93d3145c28789e8818b031480050d78a2e435a8c1cd6b081145868b0861e88c318dc15340b18162118424751818afe0fa424382cd0b8545fe56f830b194145f614680f3054d45ee8768ccca2f304b40ae517782020ada8bac541089945ce6de8f7f216144e623e9138a2e30cec1585003802a009c085467187d211ec3389002a2df03cc7df516d81e635b28b5c0a3093d3cce799859ca2d303940904f23a2523c8a8b3c3bf032145961dc8190a2c725142898a36a2c319b4226515f81fa073415d515d86ce162c21d43c9866e0f247c0cf8105613d9e1f4847b1ecd456e23c8430a2b311a4429515783da13ca8aac57d17e1430e07990c2a2a711d44295151877e0e028a7c3371ebd45360798d76a29707742795135a26a1464288896aa26b2b24851c51312bd1a06340859c984b309428c8511137d309661285131349311e62390a29f1f0054015834e9353010c101426f84de26a2563c56d097a2b1a4d4cf8f0a22144c4d44c3fa26a30fa8a4c1c906e127464e88caea28f0a342bd82c6a28b0efc24f47eb8fd6000c289870494ff342453f514380ea01cc0b04d0b86d6342a831d063074d45061938380a27f15d46c3513da27a144428989b4a27b27ac28c8c52a15f07b41b34d0b88f6342c79150a7a15e429a89dc59103c612f42774f8f939e146461c43e387c615247c7513988fe2e7a76fcedf0b8144de2438ff0a26b144c28889aaa26711fc1e64f8f9f1e0db2898c12d08a144be19784d8a25b03bc15546718ce2181c7b3512b864e0e12894c6070ce1449e2ba857b15f141ae83582aaa247145456450cb8d56188486591230a2e44966c0896aa24736045784c3f987e14644ec51218a2e263a88fc4c109b14476185886aa237171c29584f104be14da88cc0450192023a88bc51312ad44561e484a6a22703ac7bd5111898206e41e250258b3a06b4812510f8972139a886c58f0ad140ce2a19032a2170ee41e08538a21311941f79107809e012c1b645d58baa166a882d0450709440e28d82710a7519461858650a20316e41d450ff81e6101287ec0f320dd43ee28a8c38a1e30ee487850f98a3a15f42df49d18a26274287bc511147d43d62888c36a1e703cc81d50f187b20642877c51514e943b628989e2a1d740c483e50e9878214d2873c51b0a7135b66b6840aa1cb11fc2df44e789fa167435884f709cd431e28790c6a1c70a342c2845aa1c312e486fc51d09cd43765cc90db8a262612683c371078a0d2468350d9a1b2436c28b8c6ca1b7144c86cc9bb21af143c4df5031a06214f281ad0350a79435643c851311d5434e43885131135) (ReplayFast.packedGroup 6 0x47fe6a791e4a3db0a346c651e5851e0bda760c1171d81478e09690208edb000c3b651cd9be21db63ea847f0fe11d863b0847f0ed9472e07a840aa38f0a3c22d51b585220c1c16351b380ba016c2c891a7a44e1594173515f897a01748da510b834e087a882c08d236502de17f915e806b02dc01a4deb88c637aa83ec469234d41ce06c811ea0830a140df8208a06b01347ae81069fc703bc18d480f85fa203a7acc0f506353c0617e85ba9de701341a7440581e21012744c28f1b1b03bc6c3426184c241ca6b8d0350a6934ce25e8d8c892f11f47c143738092013409c42bb8ada125c17f8f47038e0f142ae856519fa0dcc15d4ac780ea01cc0af4a8f860202340e19050892f01fc23a8a8f0b960f6429e853504e2146c5638d33068a125a699c79f20be000c3f887770aea0c2476f4ac78b960f6481885351b7641f41d1449780fe2a3c21e85cb07b214f414490311af202bc24b8dc0951f01fc1a48475222211041a282cd06e213640d685630aca155c1b680f90fd600b402d80a9062e0b8491147eb80e601e41d346fb80ea01e41c346a58512080234dc11b05c50b8617081ed05cd0f261a284d886930d248a4407f8ada01fc18081c3050a41ec1e282450aba021467e91c720810b3625f834309b109be107865284bb11a435240ab86e20f1425f834e813f0c24503407fa22209bc03f8093015636ec1a1809f0b9614dc29e85290a560f7c8f6840f083212a48f2813900ea3f8c057409f84de02ac6dd8343097a024c03f9111081e027c6b291e723ca00b474491cc813f02ac12e8529211a14ac28d8dbb04de1064207856d00fe405c0d68343097a024c88883c90b6616b429e9139013e1fe404e802d0272039c09682cc879312f4239856d02ba04b418b80071f5e039c166c569158e15cc2c790a7059a44f42ce920d23fd09760558dbb04de106403f8473012614dc29c85b30ff2058a055c07f0156172c29b851b214e44f479992310f5902ae03f9111015616cc8fc40ab8ada09bc239807f0cf61fac8fc85a901263ca4055837109b20db42b2855701f21a6a055c07f04de11cc04984192456058a049c34b229101fe03f901703ee07ac0fc82891b7634cc13784bd083213cc2c8922480ff0974049807f098206e40ed829d035501fe1408093079209bc20c828101260f2405582891a6609bc1a5834308e601fc37d8021003602bc2e5828907ae3d5442047ada40e485a37dcf59211a14b468184a90272478c7d7407f8ada33f42d3910500fd0f261b884d903d607dc90f40ab81260974140828904de0d0c1a580ab245e19ec37d80f90fd647641e4802c81570d2c1a18281014e02ac8ec8317079202ac1a1834b014e47647ac843f0b26046c69387a183e20b9a38fc5650aae0b8237dc34b051211cc8e543c9898206e40ed81aa81270974140827104de11cc2b683c9035a07240dc81f903d607dc097923319fa024c26c8563097e0db421980f902423d64846852d24320c5489e86fb22163c0477946fb8df600b4393879f000645cc3ae46fb8f423c9437d87570ed22a3c38f47a1a42e1e843de875b0f5a35c43ba5233879206e40e481ad05020a2413784732446024c26c8563097e0db407c8f59246600b2049c3c903ee07e40e48289012609ba919c67b245f14b41f08d02812710640499224a397024c0b143c985020a241378371078a0d2c26081e905e23d3c102426f8ada3474137911f229236ec1b884d90aba15942ab84bf23960f2491785cb0a6e14f41eb852d23d6029405481df05ce1a6c08d843ca4630c24905d20f241548be13791491b76472c915837123f216c42d98cdaa457024c3fc91f2a4530b8c17081df062d0f260d683c90b9614dc29e91dd07ae14b413582f1232d472e13784d90aae15941b8828103d607dc8e5826f09b215742b68d1d223e45246dd8371035a12fc1e48cfd08de0a2404981f703f20a042ab92250216036421e92291a06210424b852ca45312a4218522582721a9c6ef510b8b7a350675381291c110f2691183c923ce47943a18f59093d1d0e2348d4084df3d7490d826f0882172c29e863f1eba04e47d784a9221509be22082891a6648941408f5d24361d0c79d826f027201d4914426f866609ba3a1c44105121d0c2d68281066615b40fb83c50aca155c3418011001e48a413747438b9611bc2b685bb0aba1d0c03f52259eba34742b6922509ae06e40fc81f70e860a841328569245648b62c7843ca4573d742ca842f2436377a137c26f227948a623780af07ae1254420426fa14e3e1c355826f18491a9635280ae879344f48538f8707924834355920f0c4218446235225850215b480b83c50aba15942ab84c10d0607a40219224a44f1644279522585e20812911c72720be000c83a875c9b6b0d2c6da41bb898206ec1e25221a05e4874277521f8aca155c8e5521d8a56087a66dc16302be036c66d521b809a042a6a0cd4123ce00b28d4c3c30a592bee57d8bce846308c410f80a1015a09a41f08538813f027c05583e0a34b0fdc19843c9a3523e1c35586210c222c1c582847d0791186e30d91a4a07b477429d4ed98486091413f821e81ef0bfc0b1815f01ee3b627b6c309207a18426f5c4930dd1377e7b68deb1bbd48661f7838702a60db290bc98f242b14444c1521384460c7a908c34307e20db2907c5190a26)) (q (ReplayFast.packedGroup 6 0xc6c2c381171a791b4e3698021023a1d5c3c0878506162052369c021023a0c2436987650ec6121c90c46d386121b4c39b88150e611b4e2c0831b0c3e04a43148d208c6f1c943ad87750f920a3c18d86370b020c341648435022e1ea2179c12b00220084082807300ea215c0088021020a1b4c052802105e604741898d9085e701dc176870f1cfa0bcc73f4d919bb60bcc6c84ddb80ee04a47334d91825239aa418c0670a79026e0948eb280b3026c86280588fef1e14107883086ab3b9c2718ed280b301646c887f706aa029c052886710c21c6c3cb820f0a5a1e5c3e280a500ee21bc18b851d06123b8a6c8c09b218a0a146d1484d860219ea1aac09b219a016204dc05906aa213404d81f9202d026e3f7901703ee20ec3b587c5013621ba426c05906aa364405380a50a5a21348164d9183f207f41e285571f1a0294189876b0f8a1e5c1838ef09b073b6c72b48579c8a48aa1aac7ef0fb2215c1aa879690af016405380a5107614b42e38536909b0294053852d0046495241dc5c710410d5603b80751c060d546fb4821897a162427990af202d205608b84871d6d1fde03980771b0501663ec80588fdf029418947a58ab61e923ecc09d00223d3a3e6c07900ea15646c88463070d1de605280a70a591c3e05283168b1b10641a944ab814e127421b84a084a70a1411f409b8616382202cc05904a6026c433435585e6385a04dc0791c46215c04d8d7910020d543f783391c41094e2c48f8d05de0bb42c684e100ea37dc03b8e03014a00440118dff032e20ec3058ffd095637ec0e7822104a512ae03b8e03032e01d46fb80731bb60294114825384a612aa2c6c02105da04746f682ef00ee380c03981f103da381c11f8dfb04461c3c26887cd1c4101660108059102a16343bc82ef05da04746f687cd804200440928fb51bc11de603c80731bb6388c710838f0f9a01d46fb87eb08ce11d43bc84fb02961b9a3bcc0751bee1f6436d81310ef11f363fb84fb0f992056433850f10ad0d56012801110020d541b58d651065026e437885706d2029c03c8025002201d44268821013612742338d6510020d5440a833d1c41208603a8df700f2389c912847f106620841fa831c8b1b3e3405380a500461634296925583d238ae71584e31bfd016643080a50042008c86281e90ece37fc08e80591bd940b603b8e0300f2388c715850b10ce40b442e5253805600a4150521d83c60a1410180bb048a08fc2d9853d0a6e033c90e80151e9d00762388345003a344a928c02907f604fc35d524f848649360648090a4970bf40df823ca49315ac2b7843c9f8b16bc29e44d58d0e3f142a384d4a01b15ec80690b0a48f13542a382a4a48b0e8435c46dd8a221b72921c5af07763d52920c90b01e6227291fc0eb0b6a16dc2b7857122861cba91ec28103be081a5e9c51517a548ee2c882e68d1f021412244558ade0c04347432d865a11541cd5239821e1aea327c0150c9d48de0e59016a46b0bc41004ff188fa3fc2919c5b904811fe602387f8a46347c419380069ed73d7c1f28f6a8c3b0c3414882f484f3187413c522f81b6037c1da4ec788e60db22fac2e90be91a161ec8684961701bc0368ec68847163c2119159005902ce5e48b0b061a2aaa031c0b300c509a6134821ea2eb11f4797866d22ea16fa78cc6010c0e3c5e164854908493b5e78b8ed709c63c62915ce39029639da3a7c8570e3606c43a752259c4e111c71143b9872e0ee20a1c443028545060b48e9ea12f3ee40b943b987724502732c013212d0bde14882f69bbb39940948ddca13f135c230509780520d42768cd53019e033429e49b5805600a4150832a936724940c688d491c723bc472847d11c50386070811e935b00fc08542498492427a4d5c9ab1776060c46d49ab831a060449549a7876e0ec4253497380aa015c165495f817607fa4a3c0d902410c460798ed080ff425c4a383111366264c27f89ad00fe21ec4da85751d1225ca230c04f039d0c4618889a7086e26ac0c6898286230c4484b8947244a2694176895f01e6161c23089b4a44b489421c89aa88c30a344c1811708c23482912c311244a0bb44af5225822e425c4a3828d130626d418592228623425c4a389b50b8e0d9c2c6858b12be269c1468311134a10e44d5811724460c344b943118b8e0d9c2c589a70b1226bc2c6895f0ae6155c84b894707ca264c08b80f309f626b421284d90cce0ccc1885097a12e26cc2e390971366476c4d682ef06ce16244d784fb1325476e17781c723b60ad42d986798cf20f128edc56507894736078840aa36716348d95097a39a425c4d751cd9a6626c28d9c2eb1f19456626184f2a12f13f44c94f778202218a6acc563076a0e1c19791508c1318242e146778b4e4562247c48f026e3f4433b4d5380863d3a2ebc5d71f0d21b62c091da903f138c77f47db8b02354c7c147c1a12a425a3c9c0531ab1178e23285e28e971d2c3b6c597087d1d8618291b28e971d2c40f8df10eda1f6a3a5c7db000647343a587db244a21b23a5c74b0ec21f6c0c687c08ec31f6c6f8876105da3dda3a5c7db0eda03ac3ed8df110da1d2c3c9831b0c3e3cbc43583090f8148963a5828d022e488c1868792a44715fc6a9886aa43f387490cc1291d6d485e18391e49ba70a446e9520d831a1f6a752c0031d493ab675681291c21) (ReplayFast.packedGroup 6 0x3bc5284a4b809219624efcb19031a2bf24c8c307061a2dfa4bfc5150a2233324b7c10f1a7d25b6022809092b70bac7c94949929211ac4ad81831985256e4a4847108d614440c18c42929311c447f8511127524861fe83fb1e7d241e8e08aa291330cbc1c2483988e2214a41ac5cb1e711ede2e587b68d4b14542878c388d3707048284573a1623dfc82742e3868e1212137c26f0aea15cc53382e3195215dc656857b15ca2ffc27f9033035a06c490e89d28ae715d42bd8ae50ae62ec414b82e90d1219ce0c089208ae715d42b988350af232042bd8ae50aee32b441c82970a86078c174869b230d150e26184ec85c715d42bd8ae50aee44ec656426f8af215dc2bd85750a8615cc41a8c8115ca32b441c82e314ce32c433990171b7606b402781e30f5206e48ac89d3005a476408d82a505c2187c182826f169d19ce2ba905285c715ec2ba8ae505d215d42bb8cad0a5214ac2bd8ae5107215e464088350ae60a5c0f182e322b2046c33991870d4921f617e81bf0be90e6e193839a90df00a400b810490c303c4079889490bb213448080ef1495213607880f31125211603c805d04d6277a41fcc7f08fe3272313c2510c4d209607a88159f42102a409c5a708ce1fde2b88f008fdf0bfc66f47dd8a1e2d523e4c30d0522045c6a347c5841e18723dcc0cb011d1ea60e190168f2716c476643af885210bc0d140e581a20392131c3bf08ae0e6a126c39b0702119c1da40e584c6404a05fc35f017e0ebc3c940e381c603920b4c169049a17ca3cbc42d01c10cb61df832c8c4f01bc31347859a2247923c0c2890a7a033c104477591f206045c24771850a492a3b5cff917811d9e5ca8309166d1d8e3ab87630a2e1d92059c0b316ca0c1c57b476595e62f0c1838b5e8ec7145c3adc75b15520c34584475b86160c2454946cb81660c2c36547578eae256c4b7830d13211d5e902896d060e25fa3a9c19904111d268dc8afa8e832a9c1868b068e6f2e6c46c80f514491cc6398887d01e621c2398c0ef01e22522397cea91c151cae6708e8c8e531ca474c838f1c791ca61c9838b1c751c9606086348e2f45441c2813f07691c5619383528e17241c07988988e0703cc078889e8df30c241858a908def127404d80ae8ddf0c2c54346e795aa2cec1838b9c8dc32d1456e8307174d1b4e518831b16311b3e2bf91548cbf197c15846cb86122a5226dc01500560d4a202c3ed22190d5628785170e2d053608082ff08e6450a07bc0110046073c2ef84da80b30f9c2024019829a1b8402c801100e6008c00c8025029a03dc23a8354829b01640a6884d0df101660a680590d9e0604392405980b20c4c36981810d951b767958f6f1e4d1b2e37086ca8da71b5c6af87750dc21c0c10787bc80b3016436e86d28dc301cc03b8d388dbb01cc03b8d3906a91b4e02c814d0042004408281358e6e1b3c395874906d604d202cc14d00b2165c6bc86d30dc21b743a046e1829a016427f87288db7165c22046d39af21b4c37081830db51b8602c8d790da6165c27f86e103061b9a370cd790dbb19a422046d380b21f7427e84ff108a34cc41f414d8022008415186d3028e0414039807510ad04d603c807300ea04d4370814d1c8d1b4e369807300ea1bdc334870b02721b74377470b8da61bdc33482a300420044082884d06a91bde36982a300e601d437b813908e6213420c87eb06a91bde373850f0ddd1b4e02c82a300e601d40088021021604e439786d300ea0a8c03980110042042c09c872f0dee40ec40946f785460044010810b00e601d409c872f0dc214246af46e180f201cc03a81351cf11b4e81d86e08cd311c41a287ea8c6f01cc03b86688bbf004401182f289b70c046b443558ffa361403f43139aca00640398025004200440118107021611a407b42f3850a073a052c07900e60e9204dc5a7014e01e403a91fa80c70a1429b405985e6016486282e9052e203c6d1405985e6029418980590f2e1dd4177879d0e623bc202cc2f300c6016402f809b0f8a0d543dc409b80c602941798d3b00b2017c18984db06aa1dac183809a86ab0294189802303d2029c03c807700ea0bbc1028d5b037e3b2c2e383670b161f34250852d1dae0d5478584470fee1c2a26dc0a505e60c4c031802303d2016402f88610ece0bbc18382050da606fc38a820f10b9018e179806305de3d0a031c2f30f2e018c3b584db09e2177c31b871b0fde1f141838867041e1b4e03b8edc8c6f01cc03b81bf101e07c411f45df8ab6159427644db85e6018c03980771a721dac3cb871b0f8a146c433886f041e18746ae904e80c70ba414b880f1a66018a179c05905e61f1402c82f309b60a146b4830103021bca26dc05905e618dc38d40639b2e1c6a017c02f0a02018c26d85de8c6f01641798da084df404413744ab824e39fa179c6370042431408e82f3014a004403a83130956041436986f70e62049c74f46f783021bda369c0751ced12ae05290c5062618dc010811d05e601cc0088075027203ac0858d65095610d4369879d0ee2209418381171d3d18de01090c5023a0bcc02f8073002201d43a9813901d618dc08547538e4a00840088075020a1b5c0778ddc8e630c24185875685e702940398021002201d4179867b027216cc075810b217e0c4c6b284ab086a18dc36987710ea620943ce8291060e))) (q (q (ReplayFast.packedGroup 6 0x4241198dff108a26ac1868581204217a436385c10a36018a0f2c2fd060200f4119849303c9211618a82f1179e46e406e41e5850a11e42d984410a7a07941e38737094e19f47978dc51786143c5e64737a0362eda37fc03d06020bf439b8aaf051e16e4374812d1d8a0bda215c42b1146426c550442b8af6167474a86ab0d5234e46a78f2f061a40846878f82846716e46ff823316222a142c08a05116a0a346c68b0f086e060c583423384660b0a16ec18714150b0e0c68253830222fa119c315086e0bc411989ef15162a6411dcb4f207508ce1198181110d08ce084828d169e39a473f82c3061637745b54087860e0a446218dbc807b10d401e40519fa640bc16e403d8b720c041198dff00a200f46d083f50df616dc2d6808707060e1c6ed86a1004e006c8e284c703c648ec7e7865709e1021e043823307ea0a1424285b3072e14f2043c301007a10cc075805105fa16b4043850f1bf61d9411d82ab054e06b4145921d168a185211dc5e70d6a3e1c4d54087860203ac01e82fd1c1605f411d85e70d6a021c5118cc084770c6c46181ff83022c32043c59f1f0e13fc60d405185fa0bc411983f5060216e40439239070e12143518ddf017600cc028408784660c042dc8dff07ea16cc043848505c60e5c6ef86ff1e9d037673f81251d4d021e119803d060216e46d0858d1c7a10cc04386e9245e04fa043ce731bb20fd42dc86fb08561bdc04383a907ba16cc10388450a6d021e739830105fa16dc2d68087011608ec057810503fe0784013909301b908ce21a871707ea0c0417e85b9086608cc1b680eb100e26ac7c386ab0c42094c18d8a15031a2902129c8b915fe061c5934233807a16e4180896f073a0c9c1a891090086094c1198c41a05e080a4b7c3f512de376c732836c900f23f45c58187188100f67f683450b720c0421a834307ea16dc2d684331bfe10647238499085600f42b486a122a234fa01ec34506960c042dc8565097a135c4038d591bb6006c64f803d05fa16e42d98ddf05e21bdc17381df1c8900f618085b9007a3d3c37b8f63047d391e2dc83011bfe3f942ab8dbe8def09f414186f69c7b16e46e480bb07511c5e38b85111c7939162968536993f0c047e78fc9193e1ae411f4e3d860210cc6feca23176e0604493460f835a183a38bcdfd1fda0e241fa83010b723d746ed83270e2d38ee1998824855335ac1544e1586123e9a6fec51105fa05f428a8dfd05fa0c0471d8dd1086e144470a903b18d938564988c6f16ba38546074e3b8a2214547054e15866e2092705cbbf1c07063465b4dff885a1a8c37447659c1629a23adc75b0ec937f618082fd0b7237f2687c12d1a1d37f621989ab086a10cc28a8dfb0aea37fc6fe84790dd204b47018e0b831a287a701c5151f0e1aac6a78e031c0e060c4604e0786124792701c51520d137fe5a889231d1229a26fec5151f4e3e1c35985d11bfa44541848b769bfb145458d911516a137ee5e08cb9831a32e26fbc55b0aa615842b3910a9bdb15942ad85610ace069c9104ddd9b0e28426edc13f070d10861f48487084137161868f8295bb15ec2ba8adc986b326c19c8c3489d315f4274494988e625226d1c57f21c910162b784049b430dec9284d7b804e35ea6cbc14d0cf5150e2c785429b2311c48c5419f833e427a6c2c58f22b1186e2cb861a99d7119467543b181964912118c2ff23c1066e0cd8230818b0ec40624d7f8af2139a6bdc01323cd35762d68fe697d715fc7b24a838b4e371230dc5750c352a065f58bff08fe2fe23a9c753040d29ee0258f84873b0124193839d06a129b67d48efc94cb03fc07c85da9447060c0c688d682fb05f4536818d1445297e183881a94a70d1416684d90ac613047638cf720d929162cb82ba9137045c44d4a37833609a2507c589202e07b472f489b861a0a4491143a18602214a0f2c1c306e21ea40dd82850b8e018c6ae91dd1a420e848eb41ab83ca06aa40dc2911ae91d1e2bf83091faa3b542e1474581d645e20beca0f144605f444d874715022a0c53d857d1036291451b843714be10e452983371ed61d146234747903629142cb8d7b057643ba0bec89b09c22a0c184881b148a28dc0be8a81086e10e452f8a530afe453c32d8f2f188e170c3a2c301090e19dc532417d95060c243a287470aea3e9c799859d076e1ad42f58fd5031205f41278d7e9037206c6af4d7b9446226e0c0889a9acb03c47d647b78ade1eda6afc5cb08da430240dc4a90b9614d440d8a8108f2146c0ea8a8294eb0d146dd481b886e11e42e58a5f095210e45298a371abe14d4541851b1036196c7fb8f5f14ea0ccc6dd481b8afe206a6afc4a90b96357685683c31ae1351e75881291c2934f6287912089d312e428e84e88aa305ac2a84d39973a03d446d4d2184d208fa05ec1c3202e02f483d4d0788322bea670c06f1f951636026858c99bf045c1654cb1809a10647ae810a993b0a3c1544c7f9d4204a46fe49cb8a1e267a4b1c963218a272a621c7db0d821884092831a974f35ec7c34b8581de03cc4654b658c220aac5a7c0ef01e622ea5a2c86f098e3da400a810480c7171c0314b3b8d82353c3378fa487370efc1cd4afb809a41641a9422580f608946ca4aa3802a009c0834a87804e00ac7c78d0706a52946519833d94520cf45154659809a1962385c70b01e2) (ReplayFast.packedGroup 6 0x50403d891918b62d1c5fc8717111e326a03dc43504a606042844051828204d402c803d060216e41618b07175223445dc8131086a2e4c7ac80f507ce187c312866d0a9616943cc8cdd08120d9403d8333074e0142161c03d0602050409a82c3175e233c5828435172222545d5871716e52256161803d060204d45d7843517222c144678141111f38ec7f6444d850a113429b46d79782143c5e542c38dae0c0409a81830586236236bc3010282453433185e701e60c6c36b48619ad635da42ec20b05f11b7e36f8765030622223b2c18d0dbf288c50e444d860216cc0e1844d1fd919f60c689188a8324c428789388a13240c1c8c0f302f10b0e21a88ca826b0c0409a814105861b7c1c885090a821ea446984ff1f7515066c588d48a1300f41c886df02820b0c09a85091f7613f427f867d0eca04c42a047658f522eaa33ec3010b6612245de45418b661ea41428bc30a7a14dc23e83c70a36129c8ba867c8a130e4436f82c3028204d402c850909fa13fc5da87a9176514268238bba872300f409a814105861d940c3831b0c3e404433680591d2a150413781311402114428483908ecb050409a82c30636179c35a86df06023e1c2cf8fa309fe24dc18087a912651b7e36f818d0ec920967d98b948ecb0c0436f818311911b7e02c8b7502820b0c1478135007a1b7c41281310ec9209602c830111c91d961378d868dbf050409a82c30636187c8088e0700b230221c8ce07198500d601a8fdf1fe90b0e02c8391160e0c04161439186020e4436bc18311690e46180805905850b763778b208283050402c82fd05ba060450e42dd8306050617e830100b222540c68888826b04d401e830105fa050416e885c82830bf41808059072204d40a0818d142d0b761c882fd0602016409a81410dbe03c4444884d113d05064308a4c826b16b42dc82fd060200f402c80eb05ba0e4409a817d0a1e1d9209ac72707da0db49088d2f06961b5c09a81408daf27ec442818713e10e4616e80eb007a0c042dc85ad104a223c44e83ed06da48441a583910f3e050407788a2872303bc36b4141a3b2185467a81410721227618088251709223e4128301111e03bc469488f8602209428780ef11ad221e0608ce0909b11f470a4825831a016418080f301d616e4077890307da0db44128923068a23dc2888926904b0c0402c80eb01de03cc48188e5025616e41f6836d066613fc2cf86b109be0d8a36fc05906020bf441286df109a03bc45f484d86020bf40c688248dbf0bf402c818d14150b7617e83010dbe209402c82dd031a22fa16ec2fd06021b7c412805901de0b72412c8b501de28123dfc7a917291b7e18080590dbe0c344d54703860e1b7e1488507824a352a244c1c3050a0dc429b844d837614f41d88d2084c3098418b43b38e0624340778a56872315942b180e9823603a2187cb770a1e2dea17acb7309fe2eaa123c50f02f908ee098916106350856043824682ff06d40e0802c810f021c46d830d114504ce47784ff1265016601e830105fa088421b843300b205fc10a830f0266247c403890b02f22312099c5750b3a1aac3108b65026608ec45d41338aea167435a85eb0d56353c310828f06120c6c2158e151faa0bd479980f310ba04cc0c48489049e065436f91ef0a0e3382187c893113a223c443888b0aea38542ce84790d56195415883371abe223210ac18100b105fe02c818106020bf444f82fd086e0c04219803d121a05fc48f88bd04de213474a417f82fe08ec462417f82f243cc40341799f4235da02cc433086e00f418082fd00b205e446588d921e622220bcc433144e05e484d8b9c82f310dc5e7405985fa0c04412822100b2286c50b8a2501e21e2a02cc82511422ebc5cd8807161e1efc09883e700b2196c331817902fe19b480885e50bce114422691e519ba32741d9830f07220852450c8250aea03bc74a903b1601209646788cb11b2415c4444807a48203c40778a548def0c2c18489ee847f47f450841e5860e0bda043c309060e22ca028cb83066e2dd201ec1e50932124c23c8301010e164c01e83f50b721bec6ff823f088237c417692290dee014238bc33b104908fe11f81e50602124c0438717218a201a11fc1e5092600f436d40519e760c046d091d900a2022c0e0823e908b143c629442b9142381a119ca69112e061c50f41e5810e0fd418085b90dd21a8c6944087807a0c0417e823303ca10ac0438307061222cc3738abf104a0ccc19d8fed0eb5021e17e8301007a0c542dc8dff010e10dc178810901b9021e18089ab0856079417e8301007a08cc2dc818d051e211404384790dd204b490b89f58c72188c30082a7117304948f44845830222aa215c1e505fa0c0401e8233062a21145018885061210ac0c389fa885722144fa8437021210aa422c1e505fa0c0401e8233117221140c0889e9173079417e8301007a08cc1838315021222e421b889d0856295245cc2fd0602079445c8a238302225245cc18d03cb0bf418081e5111222e4512843712df060c50e48b985fa07944f88a27060200f411988458b020c342dc8fa70b3a11e435586e91a9e478a215c2f101e239fa0f2c2fd060200f411983f50b7210ac18081e5155e228c21b86ff83062a9a0f2c2fd060200f411981e5108a10dc5e791b90dfd21162dc81e50dd204b417e8301007a)) (q (ReplayFast.packedGroup 6 0x324427f8bf693bf2fa427f8c7093472dfc27f8bc2932334f438a48ef85be3f3c7e4919691c7409c8f848c9a0aa348c53980eb0585216e07d802c9087158c91347e38c22216c7ea47cb825a47fa001c0f900051c568c2898c8e0b076c0db82048e0731ac539909b12591bbe827910323211b4e1ec8357238639d40278714891f0fdc512438f861a125c23e813116750bde1f39183063506261c9811383120b74089838f091e1b4c7c38fa70e061aac3548d4f13220bdc471813116e6061c5fc46d3871e0b747c386ab0d52353c369899105ee1c14377470395fa22dc0c38b1882270624220838f0af60b742478f870d561aa46a786290da60a4481082c9022604b4464919f026237ac5b941138302044c46f46d395fa060445b448f91de06045bf438f85ba2afc55c88a5153a3e9c23c81870a2a2adc6af8ab083130b745888189091e1c0c1c786d316ea3e1c42186a908fa26445b947c9950211f42438bec8da70a442398f2b1a961aac092818d0c42353c369920305fe04048bc438f96221c0c16e8189091e0e3c382c84308f21f246af843317a50e3e3e4838e8e070b745888189091e2c6c4ef8fa708f2357c3e5448f96fe123c0c68c08891f2c841488d4b022e10cc5fb4189962215ec16e89a30e0a06242478b75108616748c4847908fa1aac5b88b731a9e11a46e986e8891f123c0c68bde891f051c089c2910af63cac42185411a961aac1db816b024a06343e481131a9e348c247920283131c1416e8b111346062442184791abe0de20c4cbe116ee1f8c3ef84a3181a15ec3e488430a821c0c0b583b70a42062469180b093472c846088f2b0d56353c28b851505ee268c5ee812d169f0c045a2c08d08ea057a589c50f18352c4655c8b0f8a1e2aea583c11705220c345838d7493230c34797901113223e0a586c11724452c1e31587db1a9e264623c899105ed2c0608b84870fb5264609685e28c4f0c3414885750a823cac35586a90d6a210c0b58d4f0c5217ac1db861d058e3f5406086268ec311d43b046efa0e22fea16ec2dd153a0b744c88afc85bb0b7418386ef157d0e4e1438c0e871f10cc5f7438d87da28921c5c38f07260e341c58e5487273bdc1c98e58871f396c781838f1df12b767bd8aaf81d620b21edc30107b52a661028201150f03347a74a8582020b0a53dc0bb0d5d031e0638a3294cb06b444ac28506ad000e0018894918f000c46348638006218a1fdc00307f5295e0018a7a82ff000c0bf4a5580062992529c00314a5002600180089243000c4904a5180062a1a2edc0030bb528960018f44942f000c7ed40e5800603924f4c003239d256e0018cf4926f000c92144238006108a3a1c0030e850976001825c8463000c11847f1800646c23f7c00324010a6600182988fdb000c6da43d380060f4a3f3c00323b11f9600191868bc3000c2f047e18006339232bc0030cad1f5e0018f54815f000c057402d800600b23eac0031e51160e8028e4e88bb0f942c184b508b90de628a83788fa30c7c10582711b611f2e28a8b128f3f431455c47778a2630623b0c301011a44140b0836522611d76493874b8a2e272a393d0f31465031e063903a8e0b2c6c2878b1c8db3355c4ad43db811a090a13fc27f17aa0de62878bd8850f143c60c427f8a2a1444606410b957e43244d140e397ce0f6c60740a98006464a02ec00301fa477a013c003011a0d5c13f828708ea058446383d523860de476c80271f5d016e071811e803f03cc74a401b82021fbc2b38ec6801f11943f340038f3e27a400182ff0f3e15c475d8cfd2419000e02e80030fca1c9c00d805b015203ac07786d90ade000c3f685770b3a1aa435586211d4a1ddc308828f035a003c00e87cb142e3aec2d1400f88e615bc2bb80031d76007c00787e1096a06c422d870507c60c0441a83508153000c02e87e500361fb42bb859d0d561884393831b0eed016e001801b0fda1c9c87987d0803702a4393800300b6006c00785a11fb21d2c3ae87d1021645f407986250b4a35dc3eb8761022e1f5421b83f5126d1d8602d8e6c80bb000c02e905f22be3baa2a7c28d0b020c2c82786c10d861884300854f0591017600187f100ba13c428d80030f3e150479987610eb9288e14690c2942f14648cd4a03860e484c7934a01860208f21abc30106ad27be2e587f693d306047e340a99e7602a23a5c439086a1d2a054c0a906321e7c001875d0fe20c2c7784937a2b637c2303c6071a61020e0418f1c924f3034289899a923314545924083810638a2485cb270a3225da47bc291051e27ea01bc34508e200da325c02900360b0c32585f491cb11d41d448d1996e083c5a848cba05e08f2463c075015d22f65288a4f066e290a45dc2231c990aa68e580f5055122ce49e891f090e245a450c131230122762bc8adc912b3ca41b6488f87d22e42431c5a70ad20fee1fe83fb005909461ef853a8427065c128821282cb059c0b29140895712ac704471787820e0210acbd718460cec6224087842a021c463455f88fa11ec5fb45419e563cc48274509827238fc7e0444d80de01ac72844098b9611b41ec82538a7a0e94064825285870ba44314253874a157c1d1414193d24002028c3451fd900f601e8301026a01442a0807b8b661132028c18100a101666578511187500f6028818d007a0164180843500a2) (ReplayFast.packedGroup 6 0x2bc25d3c28d227d2db629484f0956f0c046744a9d80f641ea43cd02506e11fbe1fd83828d07071c2fa41c9a222072401642e181be486a132c4bf09820bd2048c2ff19f9019613285cb05c2421c032868304ca11ac3f782e10b2e0aec1ec83df01220a1403d8fdc85c31a0c03282650b960b8429a8879144b11ac1e1884090f3172c8668d708fdf004c1a588d50fdd0b8603282650b2e0aec34183d905c22a740d690cd0866186c03282e100fe13f4512906f01de21e254ec3c50aba2a1618187b680ff01fc525cc4d0a322792512c9450a3228a24cecc130a26267246ac2cd0ada006426c85630aba155c54e46838b2e019415d82650b9612245b58a4b00ca09942e58683206214d42cb82bb219a2dfc0e482e1003214b41e1902312b6289426c468380ca09942cb82bb219a2dfc52581c90b962a1429b8b6b07ae0f7c2b680190b26235408d8f4f015e256c846923d09b247441688682950b0f5c00c800880ff1444289807e949709940328597057643345bf837105c22896199913d1f0e289435548d587b234742548d2887630ec446a4a258c96249a4ddca0b061228724d9cf99124f19542058c2491ab1ae406491f288073eac20141e78b2214ac0f384ee918f231c52448c9973a236c8488a26860b023c6a491f284cb01942cb82bb04ca26aa170d11100320ba414b81c71e8e0f1415c84bf05ea3bca132c59700ca0aec13282e12222006418288c90db60b34049802d144a3e1c3548f2f0b2e10fc811847921f223ac0c38c0491932db42888b7a860b165c03282bb04ca444400c84fd08820b3404987d50fce00b446a85970aea10fc2c9811b11920c141848d2705ce07c4811847903aa146c29c83c70d022d4a46ac4fd11aa060c5da48dd830226ca43cc8790a322372474c8e917c6426c51a48c99f4e11e469448c78a2205f232ec4d90cba0f1243ac3b10a711fbe00c8371078a0d2c4ad4727803213d2325c7310a26350a27ac02d12b60d061a084d885c3165c03282bb0032110421f8345006e164c1b884d900960f2c4ad811b204611e417083051f4e26aa1eac3dd07aa02ba132c597087e165c0328dbb202e013c25e85910ada006427684f508820b341f687ef06fe27a42d492311f9e44e47a7826489eb13d46dd40659496192c2b78bd300ca16fe2e582850b460c042d3853d21e24752032c0651496192c5db8bd3150a231c2df8bcf0e4e13f4519899b16361e2e7c386b50bd61aac6a78309174e48247ea4727956e277234cc9bb0a3230822dfc8750b7d192e5db864b09fa2f84393887d124d192e3258065176e292c6648c0b18d6322c34c8f2d0d561aa432a8f2f229e16fc622469998d63594496464b976e292c00c859317a6232427e8c1117c21c9c2b882e9052e0b0c17f864b01d602a43c5869917f51c9e27e872691932f4c2c98065176e292c00c8cc918d615d45ea857105d20a5c17f864b0d121f944648ca30d33169c71a869897ab43cc53945bf8aea172c09983d90a3646542df4bd380ca2edc5e78bd309fa06044734bd380ca2edc5e7818112592f3e5de84fd16ed2ede27f806509f22e0e2878c1296ff172c09983d921d610225bcc51313b92dd62888c4496cb27742898cc4962b3da48e24a4b94962c5427e8b6518012dce24e8ff3077614d25b2c18d162a13f45258b768c6b3e1c35a85eb0d56353c1848ba71faa194c799818f0a0a18d258aca4b00ca2ef40c68cb4956f14646224a4b80ca13e427f8b79144b06346014a0788c616ea4d1c3ed0861231e60884fd199113b629484ec90b715bc2d383ef0ad11e964bf8c4a85eb040c42d413f8746292c1d241338b96339a032c065116e281c55c406583c613c4032813f0266268c2ba81e31b0a1e9417a90550866210e5b784ff17291e9629585290b9637ac34c838107a20a24463413f9346078c2788ab702663e1c3548f2f0b2e146c0ea8ff108f20bd409f844080cb01945b2431784e214da032c0650266146c18b8f33061243cc219876709fe2c52216c3df0a790c5e21990f313bd01960f184f10266078c6c285910b2e006428d85290a560c5c799830523e21e9491d811b015e002442184410ade2894032820314ae05fc21647a582663e1c35586210aea078c6c285970032159c14587e71b0e0a9407581ad243a1104216c2e313610c5e295813303c62dcc3d28317085a48ea5b9c1e30266361429488e321e6277c1f6856f0a5614a40f18d850b2200648118423129202bc00480651352080c54eca5706d904fe1f6852903c6361400c85e319d60e04811842319ee04fa4d4c04f13511e960f187a4826704cc45b8a9d1573452c50f4a9d826622dc503cb2116ca146c799830911df281c27f8a0c916f078c2c888ee826704cc4d1876d03c622dc5b98f870d523cbc55c85911e6644dc18282f51086118c1da80e1234d22de0f1847903aa146c2784133953a04cc45b8b738a362d9245bcf330612060446084ff116d2dae2cb843c826706040994a9d8eda172c54e852907ae14d254ec76d0b9600645b2851b0a562a740ea84791b820f7c0574a9d953a2dac27f8b1296d73cb43558621199a2d7c30881ad243a43b25b2c1e309e123be14b82e911dd28c651884ff14d12cee51584ff149d2c8651d84ff14f12bf62878a5a95732e8427f8b70956f2ecc27f8b7495632e842878ba2953b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc202ec3f5038a06dc02e43f585fe1a2415e80fd0531017617f805d05320ada03fc7dd16a1014602889670a1e25aa028c5130a2e2bc200fc06500fe141c00f805107ea01fc0ee801f00a20fd45bf805100fe007c1fa84038806144c4cc818d1301100e602818d16f501fe00f805107ea006403f84030a43071c276c231078a159405b4403803e014429083f580ca0f2617e8771037e0a1413b82a187920912085c5790af62b6203fc01f09fa0194276807f00a214842388345006e0dc407d88d4818f146428889e480ff007c06384fd00fd031e36d801f16fd01461fa80c7003e014451a84f91466042c7f6834505420ec2085c3f522c601461fa80650b2e044c063801f021601441fa8bce82170fd40ee810b080615dc2c7440387ea007c4ce43f5818e007c2cb84ff09fa0fd453982bb09fe13f4539805109fa100a1fac4fd09fe007c2cb870307ea0aec66284fd09fe01942cb82bb15de15ec2ce86ab0c422dd427e84ff00ca2b7457744ed89da292c28889af170e1b745954703818e0fd400f870300a301441d8c28500f63fb40e183b104891c0e27e84ff00ca2bbc2a1892c8baf172c1ec834507a241e47a543f58a42007c27e83f50af601fc2c7c0c7068a00dc075887887eb13f41fa452189fa13fc00f8b64826b0c0438540c7826a163c06342a18b2e28d427c82bb1465031e1508135044201940638ab317ca1f3c3e98be90a422dba063c2a1026a007c032859711d213e414280c700f6175a09ac2a109fa13fc00f813506021e34381871514e51e3618084fd09fe31ac38ac28503861c2e1ab8245011202aa381c59705760c0427e84ff003e01945778cc50af616743558621207642c428880eb035a009c62241358542007c0328597026a01ec14285d7838641ec13b9234842b0cdc10a43f580ca13b2150c2a122c60a841fa858f80ca141e2cb81138576044a202cabb0a2625721fac2a1080a39bc86a80f507e910160328ab321362292150c01f0542291420244ed95ea144c4b4440589fa13fc5b242a189fa007c150840382fa144c4a942a1803e13f403282a10e1639ba150cad1213622ba09ac4fd09fe1c0a00fc01f0f5204d45e741bd837a1f5200fc507026a007c53a81dd83ba264c288899e83bb144c28c8bd8826b0a843d4801f0ade0a8409a846b0b9613fc0328597062a1d6c14285370a7a146c1ef820103ba338c1788f33025e2bcc59085a30a86100a0eec01f08d6172c0328315050a14dc100859703b908063fb877120ca001a0eec1e105e234840ee8200826b0a843d482a1026a06fc202438d8ade0e32202c2a1026a0bf451843c98176080a0abc1571c420d6471241e185e202ec10441358b2e04d421f40cb8196428209ac4ff05420a142cb8065003e04d41f6858f062a1d6c2b782f10cba36640f0857b2216167412086a9017618a410381d1228e0b1c14888ee8543007c2eb90170542071c16680650b2e0aec2e5901710e214a418a830323e21eda150c5d7202e071c2cb85d70576007c21f8065062a12f41e49017035a0b342c784ed23e2101414582a113551aee1f68465070e1a8442d438f897a0f241c745d789fe175c0328bb70af6167435a85eb0e2a45ec2e585412322146c18b45d789fe1384032865d0af6277c2ce86ab1a9e175c313c18d0c4d1976554818d15cd189e5d9862716a1175e4c68bbf0f8a2c222a1c57b23d9100e49988c1061a3cca073d07d0391007e00f87a901cd0aa630f86291ec1039e00f9017038e007c80b80e7035a019485e907515422a2c4b0878b15a9039e00f8d3301cd0a867c3878d188d039e00f91110d76172c2cb82bb202e06b46dd833300ca0aa4464851b01ce2274150907502fa100c2eb85131295039e80b8dbb009e12f42c785432252039c32e81eb072e14e2464c2a120ea05f449f88c914221b744ab46bb8b2e007c15d8065202e06b46dd83330d762274438851b054224fc201c40320ea0f94530493f8a8241d486748738a2605f2438c53703d613c235dc59705760c0c18a9017035a36ec19984bd0ada163c276923119d226d432e883508ce0aa21facbe50a2626521c7d075188d0aa615082a920ea05f2154c51320ea255c4a7894d12820e3c43842a185522a5c0be82a111610aa62898959127e21cc150c28f0551039e2b680190b4e0fd443189b50542197407386ba8a430c2c2a085211f4d2afe2e583d0803f007c5b549df978633344f18b5f0dbb083c36e45218a42277a00fc01f0a0e04d455cc1bf14630a143b88245017631024efcf2b0d6a17ac2a083b72322210e0b59008803f007c4ef8b21146201944218af29463019427f8abf108715ec1468d88803f141c55c801f14623e1c35586210d5218a452788b9108528c600f8285174e287c2a0851b0a6e172c0c68a30961f18848be401f80ca15d44fe8acf003e2a4a55cc50709fe3e1c35586a90c4218a45878ab916762dbc45cc8b91ef52ae65878597050a2ae42a0851b0a6e172c2204ab995722e9e0798ba6961f13fc0328b0e97a7143c2934bcf8b2e019408945078a0e2f3c8bd4507979e138428341e1814207848cb450780ca2edc283898d0c4e25e2283c513177e189c5ad410b8a0e2c848bd806509fe042a5e7c4ff0e95141e5e7874b0a0e28ca5e7c4ff12aa141e0328575176e0a346c387150616141a5dbc9670a26) (q (ReplayFast.packedGroup 6 0x13a42cb82f10036007c36e843311ba15044d544e984ee007c2bd85990d56188412f84e9202e06b4858888089d3165c178801f04be12e413b857b0b321ac427b86ab00361b743108433135613a40d684ec89d3024c1b88a99068a0744274893e8dbb04243988e8289db42c444e427784be006c2cb81c30f5209da25cca4504bd0f8e0e187a9046209de01e83e284bf09dc12f83d10a1e264428989dd0a82278a1ffc9bb14e1097e00f857b0b321aac310827704be45f44a8427789ce143c25c8f2b0d56188412f83ff09da37447bd827689db097c00f859705e20ffc6d28da70b46110225cc25f0af6007c28785990d6213dc27683d1177a12e486f8bc289db007c2bd85990d5618848be8a1e87c70a143c6425f84be0f8c1e8901f0a1e31ac2a08c7087c7097c27684e707c6006a276c99109cf0f441e444278a222ca212fc25f21b2097c00d899107c7143c21989530dba06344ea425f803e15ec2cc86ab0c42097c2878a4f1ef603ac6e8882d213909de0c0889684bf007c00d825f0a1e00f42cb81e1035a40340c6843314d1097e00f857b0b321aac310825f003600f42cb81e1850a0784122425f835a143c3e78a1e8037006c5b54235a1e627f2118cdaf09d9083e07880f31115044e12f81e8821702dc11840918ae2024205cc1811149006e10780b90b2e006c15d80510b2e0bc42b78d9f0b4610fa00dc20f0b2e006c4a580508173165c1078113046a083c42f810b017209dc1f184270b2e0bc408b81231d55109e289898687c7006c2878bbd0972139c28e8bc28173083c2cb82bb0f6e109c05c84b9046a083c239885f0216007c2cc86a90c521ac426f86ab0c42206c28788711ef60f8c199812b06c521c652f8a0c9037143c3f647b7841e165c08082ff087e29ec1b487b68fdb144c4e240b9884e08d4107885f0216165c40d82bb003e166435487ed0a1e0e5405c8a729037006c2878b78884f08d4107885f0216007c2cc8597116e0aec3548629191a297c5ad401b838e006a13bc10b003e166435486650c5246745d18427178908d6107830110be042c00f85990d5215bc2cb827712960bc414282bb10362bf433286290b2e045c21282cb07d208d467e843e90371aac31090b1035a257421f47ed8a1e322a13bc20f0602217c085801f0b321aac3108597050a252c178817d216206b411e824504ee257a2ebc34506e1083e40d820f0b2e014489a85d7087d083e40d820f10be042c00f85990d5618843f6887110f2150c440c513128521e60c087ec90e305f4438887920ea39bc0d680eb003a146447747ed8b2e10fc40d88c121a90f8e35586210d520f8c87140b9a0ea02e4737420f903622040e38265041e44d2334c5112145083e2cb843f0cd2220440d87ed0302071c132801f2222144457f821d1306083c77247ed9102071c132881b11820772334c881038e099440d87ed03b90996689866904c9230640d88810fda175c85b47ed90be042c00f85990d52199431488c10fda2e8c8ce84278596109c212854509ce16f45e647ed90be1fb24abd20f12f90996132801c9183324c5e28a5f16c1220640d80511036230486381811101254e28989789183206c42f89910fdb042c00f859903021aa431487ec9037217c2cb8285103601ec0e182450792078240dc597103610fa452c8a51145206e4a9828510be042c2cb8189103623044b089570a22172c0858e891b1a2a545448a8d0a8e0f6485c8d7e92af172c4fe89ff13ee12dc28a8d7f12ae27ca4b0c50f115923060be88b11d122a5a40dc95310be042c00f85990d5218a440d88c10a860604764495d848a1edc05d812e9183143c48888d314be230240dc01f0b321aa4314817d103639ba4abc3d92171254e2cb894b887e08060df828505fa09142e5846b0f6e0c5400382011ff524fe46e8511170d23be2a188fa8baf23542eb470585d21c12013c301004d09462e58250884315fc21046278aa637b20a6c02311dd006e313814d00350b8620982e0926f0f647a548cb8146232a499c0291af524b62d58d5c868312fc1a043f187e2364205ec07b0179248e2c38f18844b09c411248ef802a29420b4c0c102d123a62ee915291ab19a452948cb814e24da45bc01f0b3e1aa43148517116e263a464d0ab20e902e601c8629051a25cc05c48b792d6272452f897c8e63144c39848af9bfa143c39bc8af030241a439b48af91a6063449148a5831a22aa44ec96f1111223e1818ce890f3007c865859e90e34494441485f87a220fe2cb82f1003e3bfa40dc0ef0fdb245446b8a5f11851d8602686608c4f05343f64567802e022c0269062897724ec0c08bcc87a30f4417e8ab887a334cc45b83d087e7159c1f983f10fca0ae21e8c4bb0b9626c40998d7907a214a400444bb89c2264402884bb0a1e182e28b858f831a276225dc6270b1d0e6e003839b08610fae186881a8597045c78b41cd911e2e3a076c3330ec102e60768629022e35d4165819304ae02e4305800d09760fac22d41bd8b6608f200dc10100363b1c0e681bc8a8314742a047dd8472217a3e9c085015d1f3e30890b115251e3691a827704791976287865c81130c04044869a8d97232c10140b38d9602ca38acc6d213624ba085c57702151c2e00c81c704611c0e41f847d1909163e4ef8af2860b011c1824507821e0ada1facb8d060e) (ReplayFast.packedGroup 6 0x1bca198cd7d1dc1062e0c5804d007e0acc15b82ff0b660cc41adc41909cd0cc688887811e9e044a0c5c03f05fe062c55182b3056e16cc3c086170225062e01f82b3056e16b42d985710206062c21c84330b2a1e0454c8f4f022610440d1418b803600fc2d982b30f02040c07d8371056e0c542d6857115323d3c0898331086a04840c54331862a1d2421f83af1a810ade01f85b309720bf4699811c856b0fcc1b6410186720cec5c0818111e1017602e830d06162bfa02eca8906122a7a01fc03f066215c402e82b5106a15542b08f8d056e040421e42b5856a071c0df89b080bb00fc1988571003610dc3a483150b960d6c41a8d7907b2052c003816f00ba0ddc05d86b686b70cc421b82b5038e062400d874908660c541a6813b1ddd0ad601f83310ae20ad42b08cfc86630cc440787710c4e0f22198c03f06620aec08e43319f1a1ca42ad9176863b143c657431396b22eec1838aec855f0abc37042bd802e00ac03c886303210abe483830d23822c0a14dc6ef0db90a667a48f1a849b13f427f8c6a847b1a6428a8517134906de927823c827704ec0db8c6e84031b9c8dd830906162a2a089c209022608120e2c7fd0e0d06de19b833b189104ee19c833b184d047600d8140813b0ed418e839921d2093204bc18303022ee201fc097013a00fc06680cf0275027604e82b7053604746ef409d813a025c2e484b9086e251c8ed831503171ccc18a87028297169c503409d813a052c0e38661097645220a5c09d09ce062404e83150296006c3a48d4082970c5404b857109d21584157801b0e920d6c256860a813b025c1008097087211ac18a85cb00361d2404e816f19d1027604b85710b1a26c204bc097013a1c3c01f814b062634ec053849d1a823ab46ad87871a6a1e720a5cd3b1bbd025e3988729057a06dc0e381c50532025c1f889b0812f0af40db81c5053200a420c814b1a2a025c04783dd023a29b43b0414b882e106415e82af036e071414c87d5038e15c43b48dc9029614cc0c58761091e10fc41c8f8d0b12155c3a983e3066202b41be8190891f00a418a848f0e071c0c6a0418b805204720a5c31502de425c0c5814b010d1da620b8419057a071c3b447038e061bfa15ec2bd0832105c1b8878d007e02ec06787688f1b0ad415e841906e2158420b85710c161da488c82088ed30ea44d84761862a1cce16e8d408e6306fc820803f01761cae06682448e5310ec220858b1f191c0e05984fb0eb50df68a283b484bb0df412e46ff9c2604a475746ef8e0632b423d8c968dbb1c0c65f403f99c63d3c01f82bc8d4341dc66044ab89563a9a347c41920691a162238e2c8cd304ac399435b9e0a385c1ad8f088cbb1ca43958e8a8c6b00a41a9460b8a6608222c7c1251be516361b4883486fb0df4057455f986231542438c3a85eb40744f6429985320bd22a0c471074d14866a3881f18fd0e661cc908a8a1700a400b810682af1f24540855f1811020e0ab80828a0f38b4702850b1c6113b66478ca7090e333a17ac2f5056d13a615a82b700963d32273c04d0b1a00a408344bb8ec20af225cc58905de0d9a205c95b0fce1852204c6851eae357a158c579221d0a8614281e3054105267038149063503b66bb82b101d603b21f1c6a10a0d0f3e31b87e10d1e02ba1d8c7a9076102ae04480aa84bf427484d9080839b463c0e6423588ae3faa0f0c5a708c627ba078c1211bbd02e607f80f912b5006e07880b9155a078400d80f101721da4290883e803703c405c8af100a203c405c8aad003607860c088b080370a1407880b9003606fc1ab91228037006c01e80f101722ab42cb817d046a2bac0f08433224e06b487e8ad2846b2be431a8a96817308d405c825f071e03c4334438f8b960f646bc8409157e04cc8188289078202ba12fc4e70b2e006c01e823501e2007c2cf86ab0c42097c0f04277838e099422040b981e208d445280b90dfd097e0d681c30a1e22b489689fc846b03c411a825f04ee071c1e285651a8a042a13bc0f100a2097e27382358b2e0aec11a80f100a108d6078801b0b2e0f8c12f84330a1e08d4567425f8b2e0f8c32e40f1803e15ec12f85990d6a17ac35486291e5e1aac13b838f01e20f3c25c840b09d23d1c19984bb124e255c1488307024a0b22274c01f0af6166435a85eb0d523cbc4d884bb8b960f6437784ba8973006c219840b84be37f41e7c5970576097c13b838f01e2102c17f8571003e26c441a8315079e36e2205c60b1c0503c61c78277003e15ec12f85990d5619544c784b911ae13a45cc80f108160ccc28b8f47177d13a613b825f131e0e3c4c881c706e20d1490344b9871e097c13b87bd0a4226421c7c277003e15ec12f85990d6a17ac3558d4f0c42006c0be828d054a0e3c25c84e9140645f459c44e9a2fa26fa25cc4330b1e280c0c68b54871f05f47bd80eb131e45f48598b99177e34bc903427789ce006c01e801f0af6097c2cc86ab0c42165c0be90b1035a078212fc57b097209dc12f81c706e20ccc1e883c9071e13a42cb85130a2213b45bf844089db30944d980f110f513a60e382650a2614440c0887a871f12e413b825f038e0dc419983d1079215ec1c7801f0b321aac2898655130a473443b438f87a20f240e382650a26485213bc4b904ee007c2cb82f104be13a480b81ad071e1b72274c4b904ee))) (q (q (ReplayFast.packedGroup 6 0x11cc52a836d098613241a884c9011226c20e7c01b08e642642b181cf0fd6295476341cf8b2e132400d90990a16073c6cb830106a9073e2b18cf7098a15940f180230bb6073c0468cd90a82080a0e7c1e30a32073a2a0c1e30a332db400441cf99ee078c0118abf040610fc0e7811b0602117c91d450b8ac633dc239803301763d3c052828914aa1e4c29e45099c1e38442238df489eb04c46a644e9862a001a273c35f1c2d12ee00986348973028433540c78bae031a00ec01d018d12b623584b08957431421f448f80ca3cd222fcfd31f9209021fbc3f7234a10c41df849c81d30a7c074442d8b9242fa215d111069213d2212c51d02f90a6614c8f1e882724e407a8c7686cb39d48e1833306ca36ca208c3010ced102e83985088813016c7b4811e880f21bc1f843f3867628f21f1c1b113ad0f462d284068793069c0db416f88e205bc2a041b58096073a074c3f901d105fe3108d4f075d000e0da81c1000605fa1d7c31b0e8a47921d6c4b51afd0e66025864d02090dd601182fd0732097c52183ad04be0bf41cc806511f20dd459443ad84be0bf41cc88f91486150c562425f80460bf41cc851100362d6c12f806521123234497828f0af203bc7ce43a98d5618846a7814884bf008c1d4825f07320bf4288892f0866061c65b425f87320bf412f90888753008c17e8399143e234c0778543155201947dd8b08874f00f4181424d849a3b621d1c1e3098d0e6601183990a2a21121ccc5150036019468486ab0c42353c287817d171223ec0a48b2c871f03d415584d31f110dd60778fba86b718ac31084cf21610d0e03e836b1cc50cc6079858284bb13241cc4231804a09720d5c4c50355072e0e582308597161c165432b804648d212fc25f0e290c169298e3280eb01d403c83ac85fb405c06342b18fe21fba132c2850d9502ae22a80aa818f2914063424d808a0992063c0c7049a008c00f861b0b321aac31082b1166229247f188fe8563186c463851112763a245b440c78762008c00f824d0c360ac43d683c50b321aa433286b109ee1aac6a780c708ca356409682fd2415031e063832b0609031e06385110a3227247ca89ce8657144c87089ae860b313461c8f95185d09361d882b1086609343d642ff8292240a17ec309085617e479a850502f90bbe1f491c685630ec4011801f184a311c15c82b10a2642a205cc56301723b1a174c34b0686102a0d5c29d03550b0e0118c46857303d46b790390b310ac685a888284cb06dc4b680a1043d052e2e5814a84c30cac0e242518b623562126c18d187d084e597836b1699076e1ba8fff0425071e5c58bcb06d62eba0e2c19d0d2504fe2c3813e808f011c3ee413f8c823d9a068c0d107c102de22f8a5e807f012476c40238046431405b4023804600fc17f80b710fa1a0c0a0403f827e02dc174887d007e0e3c394413f816e00fc0e2887d027d07160e38264837f3b44101413f80460502083c667084903ee0f7813f1e9d00fe083803f218a041c01f887d01f5038e09d80e282171dac667410785d202da081c8191bdd03f61b58ebc81f7008c85340918c9e0cac2634023804621f400d402387a2008c04881c700360ba413282970d122dfc39440a9a0c601143dc808f0746028c825409180463d1c01181c700360ba468c804d052e1a24048810701b21c4c91440918046071c00d82e91a32013407d83c5038a256a011c3d10036019414b810b13620ac404880a90046009405384c711c61852054cf7708e2164c14b857101fa040c07d80a91b921ee40df833f074e056c71a41bf8e0a00b2054c0fd01f6040c2388f770b260a5c054802b067e06fc1d483050be904fe7e782de8153164c14b802d0152076c2d9826105bd03f61f882b88123006c15889b100ca042c177813f0586024407e82511e9e056a09fcd7908da0f6414b8571027e0d6c2858aa3049a1022177c10b0e5104fe2c982970ae23e4c15c85ad1c6a04fa15cc5711f2634642d68b150fc90ac64d88b6b0eda006c0858f7716fd09de6668cc9056232420dfc571020603ec0df4251851209420f5c1eb0a6d09366d084c7150506fe2dc85ad037e131c016856908261faa0dfc33f1c6615043dc86be82df1ee41d1410b85d2006a05bc0b702de34cc1e440b7807e0bbc0b781c700361d241e28565222234cc18a821d016e06fc5bf90a6816f071c08580b70e1601cc198871a837f00fc177801b214e00fc177827702df05bc01f82ef049905be15c8315007e0bbc2b8801b075e06fc17e8285048a02ec0b788350f810ae601f82ef00361a840c682b8875f00fc177811c857300fc17782b886270c4c37c874086ef45fc5d44097812e0ddc0c6892884a347741284399a12a42121bed09519950dde04b88d88573006c36b423d9c3e04a475c418b8cd2163c6f44101847a3c3201fc03f03160ae4080831505fa16cc768876323790ae60e383c50aca0ae2126c01b0e9104067a3818b007e0bf42dc85b302023e342c585590ab60db415c915d0ec60ad412642b79a922afa126c31504990ad667181f90859093609184aa847b3c141ae8e16820300fc17f82fd056e0ad4394818902020f647a58d15010504060c48763062a040477782158276093427e821482031d8c18a8f070312040411e83370ee90ad60c5803f062a0bfc2dc82b5003601d403987491a6e) (ReplayFast.packedGroup 6 0x172c064807d1b82080c01184b108d6201c04a8511148e30ec0e38c26812b201c0be8caf012a31da101c08f0046172c03e85350a7a084c0648dc104c612c423588070212010c1018bda84270dbc89582f284073a6c74c835f1bc501f615d807c838f05e4109409582f22d9a03ec263011e071c021808f0406388c047802304c601f4101812b012a2ff451c8c1d047610cc5f38179163d08ee51c88ed04a2121c1f4823b163d02561ae8f110d1e3a4203ec08f04060adc0218e2d0576032479083df04c6008c1d880951cc601f40958e9b0866042215bc08f04c60aec0e3c2b70302071a15bc939123e0dac47e4263811e0bf40e182bb0086007c0ad802304c62a14084426380460aec2e5808f05fa010c00f815b111e15b42e585b908d620c40fb82631d050ad619b8f10856747d41e240438192023c2e582b5078a0dc425f8043006612b41a7407d91660bd403e855e84c7008c32540c9811e459c2e584a90a6a14f41e182850192002415d8d71219a01cc13140c98b9612a4064426380360d0a047cd5f07b2172c04780c9a15a163481883c3141e14b2047c2bb04c6405c1ec85cb056603242fa8349011d0ace13185cb07b2357c80b846d074a0efc6b842639abe11e41ec8d7908da15b42e5860b0b5a0adc1d289371ea20c9c1968263077e135c0278493157e1f5c6b8827106fe3f3c4f4830300361d241598d3706a9182e6af83d90ada172c0a58f511a9214f21a1c0190e361bcc4338801068620ca2fac5cb06fd124e23184930961038607087970d390326064903c8bcf02ec07b44e79e1a139c7844541951e15022edc12d0bf1054602280db02a204122e9c56309ae0db2076c3e701d90f6e8798c7082c311d4180808d02c20f6a124c5db0b8e174c4dc824918c61ea47ad42498ba626e4142853d0bb6174c4dc8063077a174c4dc85db00c602f41248c608bb7319c00d82ff966a0bfc5c98c6518ce019463490490a0a1756184848e8ba7144c63242ff80462932135ca5f1aaa375a124cc69004629345c98249218a018c1358acc8493008c5268b930afa20244058c6704922cd2135c51b209e1b0428a86211a9e307c59a8add05fd07ae1858ede8333066413581ea8b8b11b423783748b67124429341698c1a05a430c459588863d022c7c02302090aa614682a91ef5163685685c70786364c6b840d981b213e22adcd2d1a5616ea0b0c1610416416a2aac3011a120c2435586b51a9e17ac5a2831f04e204b442e8db08a872abc7dd43fb87f64724016454183860bf229dc357146e36c228cc5892459083e10788df01de28aa1bfca8f091108be23a830110a60aea098c13116c5085641680eb0636187c31090110c8e1f44329413199a60dfc5e3853b026218448d786210c8e085428c8cbc82630a8c2aa813123320aec6634131978e0c2411786531a9e191c10a8131197908be0d6822e8a772f1c184831f0fc6191c0d68d4f0ca608be105822b13ce15041ed8554842b2f1c7ea8187126a14ec8d7822f042914ee5e38fd5044e08564f38301042a150228cc2270262279a27ac309011a085432386211a9e0c6c82691e4842b3f541388b4506ae04b4307413182622f1c5b1830919a504c62e5821518e604c41428b630a760f640118c4f14fa3f5c2ad893508de2adc28c41319efa04c210ac1311efa15bc1428fd70b461552098c5cb0a86085449a858d18e611ac5b1813114fa07843fb84f5195504c65b189350a3604c430f8fe282633cbc80891e5025a04c465585e308f21714669458d842a24d40118a7d16c6156e07a8f590c3e189480885a523ca04b40988cab1bd63e5c64a44f59f7213d210ac2bb182a16fc2b782851b6e1b4c1a682151b5115565e381811269150e14285cb0a760f642a0c541189d125e32f84968a83144466845198a2a331a1bfc02314f90bce1e08dd506fe1364015801705e50b9623f82e51b45142e011817c815f0eec05744f98832486a277ca21031a29aa1a9c40f06a5126e221849a81cb03941e184b0898b48242ea44c3a276006a0d2c1a506350e3e2c082c7236e3e0a1c2c30d16190e0632a8621071d09461c08b7117ee2c5c12886cf051e0c241c28f6d0b8206b436086c71a9e17ac0a491bf1faa23841058271044628044cb438584a22fc428e8bf284930c2427c90490a2e3cd435e85d5018205ac1244381804628b2128c2511eea2fba128d0cd097a3f9455a825117ee16045f9851b132e2c5c3e2830d1e2509460118a2d04a22fd400f83811eea2fbc89d900d15690e065f981ad202e0e02128cbf304a20e062878bee84a32fdc5b88589004628b425e87a9227613bc4cb8ab503a20a347b0862b0c4242c40d681b1202e2fba0a4c5e70bd20522087c59b1a1215dc60b40e7a08a0e14822820301ce1c5c29c409f813e284a073c38104a2130c2e9904500f2039c1c08251021e1a8c0fc81f71bbd0e068228203078a0dc417e84c11baa0e048568d0301460aec35c8ed9214d0ff62ab85650f421c7a128c25107fa0f12128d0450ac64544128809c87fb0ff4822871687fb411410180790a6a0e042d883bf076a0ff40e444c3840601e42e5853d0a6a0f040044355918a245c49e874711b1080e84583b9225d073e2e38d7081ef058c0af80db135900fe027803e8113073c00d81e3244e008c264808901ee18dc4d840898ac6)) (q (ReplayFast.packedGroup 6 0xa7c14b803d0cf600b4132815f00ea10cc2b285931e9e08c411c820705b20fda11cc04b00ea10cc07080ff052e00f433d829d053e00b411885650b260b441fb415f807a08e413e828302be08c459e426581c2012c0aec0ff027f00f4082c28505721b2a025c0e1052e0a7c14e81050796012c1ba87c081c301d4219829d007a0fb47638de506da16c407081c104824934065c0cb0a79038676c80bb04c9022e03a829f053a0a5c2b284710fd6012c6f2802d020a46945a7837b059101d614f82cd00e6158417482971a0e0a7c2b082cd00e60ba4219808b053a00b405d833f0fe215942c9815d08ca1aec11d8075010a03848eb90991bbe0b3c862818b00ca0b2c09f813082bb00f416482f108e60572178c433053e0b34039856105d222ba166c433053a022c14b803d08323b641668d2f07e21f9c2ef8d68859b00f414e8ed904830a140cd408b853a00f401f404b807a0fb404582e300963b620cdc19b0481027e04182cb00ca027a165cb7d031a301a04fc59f1f360a9c51d809f1f4d0116022803d0d350b2614f8fae857302ec3958f4e856f0c6c7bd8958856b143c64942b180462972134c02f04fd098e18d801c84bf008c03f423b87de003c1ce8386827f13ec08584e6812b19c404a8449027d084e2e39086841f0cec8b7420380460bc20f5c51b205507967c480eb004e06b492341dd80ca166a0e6c0650b3d072621a84aa838f0a1455f41bb8a1e03b2061c5790b321acc2e8913308fe154429285230186129a0ccc8611ef503ee19483528083010407d4197951e1b4a03ac0750561062618083ce82db0ef45124135805e03b2087c0ab01da431415d807b026a36ec1b881ad021e05b44d0410f803e043c35586210c222c74289897082db43143bb4135a18a0aec03d802f03ba0d14862844080f744440e18fed153a01ec1428ed904d221d2055c0ed080a3f942ae80ab00362af2090c5c703860dfc0cc40ed81da2c6a07ec0651a1103b607681210f3e2ddc608830d0b020a3c3ef80fd0b8236f41db81350c3e188431490110c8e0b241638f2724063f540b681970496089c2828886826b048407e8c111b7a45f45f0843504a2121c5838bfa81fb304415f81350d821b1c3108d4f0bd61f3c7938fd5035a280c07e413591ce06045bb41219822303c0c48065208e048407788e682432ddc6088c0f0aea0624032859b0d6a17ac3558d4f235606b418490491faa131407ec20b04e228044cd40ed804628ca055c5c70912070c1bf80aa81d306ec0318269153902f632a866f01d901fe0be9019017a29ac3d4807e817b02f40748065218a29ba074ca71143a007407489fb11ee413c36186010d82353c0f2812d1e4e0c2c2c2807f044235d40f591b514b203040e98765007a2d143168511148103a600e88f7143a27ec538830b0b0a02f403f87390e76148c29284e3071e08848da860102d619248048fd4817b02f4537801b09c202f45378a7f0d6a17ac3548f2f14e2287403f82210e721cec1ff848f1f3e0c7c2918525108502f62e3807f00c60a1429e83bd017a3c52063c0cf024101fe439894e803b01fc063801d0492008c50580f31f7e0ccc7f680fc818f031c0d680e901fb25dc2898b5481d301fc00e8134818f071c00e8249117e03d40d680c716ae171c00e824900fe0dc41998d6d217e46b2063c01d0492008c00f82b91415007607e8b5700fe2c640118a0b018e2a442bd80e916a613f42cc86ab0c42423c889801c81d3008c4648a0a818f01fc0638a7500fe1ea448540c781fa10fc03f8b5301fa2d5c03285770b321aac31080c7035a008c50582ab01d600dc59382a50a921e1c16681c92222024c33780e916aa04b479b80ef168e1d0c45f40fd80fe10d407e41c78046282a07ecb3f0f0e43141668a91022e008c0499111141600b40e3861f1b0222fc46a908f164e43145aa8933168e0dbc09180fc838f2cfc54886290cca0c4c1654199876204d61428134812b3c8c7b3408f8712097a03ec3ef076a003c8849060805f00bc231808f012a01f41c184950df6172c0048612824300cc671837080fb411403e40c986e2136425f81c8812b0fbc68e407d805e118c047915121162102021d0bf033100be03e842d012a0acc047856d00fa010c1b481210872032401781c70b42008c4da834e838f010c0958e0c824300bc047802319610326021807d06d20254159808f005e15b421c8e81069e008c21685a113690256047802f00fa10dc21c8f5d012a10b40904095805e01f421c808f097e3bcc0218ebf008604ac7a9402f80fa10b47f685cb00fa0dc46dd84d90aae0d9c21b8023012a07dc29b83d723d6071c28d8439011e226425981ad0b2e010c26487f9019200bc10082b505b900be7878e19020200bc72e41c79fda172c03e83711b7613642ab8367086e008c04a81f70a6e0f5c21c84b3035a010c04790bf0a3647ac06481c7039a144456d833115a50736858828d0c3e18942d28203039a116c87190ff0b0231d2101c5732279071e0be836b14ce286c51781c713f1032606489f31492285451481c786160402064c0c915820cc456140c9a1620a3430f86250b4a03242b98581039a116a064cc331c9e30a204ac07d086e172c26c80230872023c44c8371035a010c064853d1b82020c0238109041e094432e8a290b062f4203ec08f04c6) (ReplayFast.packedGroup 6 0x11401681810f7500b601d806d00de00b402985c7010a1dcc39182f90c3a46cc03a408580da01bc2fc87210a22204c3bd4053805a1ed4029850f0f11014e01687b50ee601140178187003900b6022803b00e201bc31d863d0a06152c287900f072a0214016805310761e22042d2370f62061c0f0883c805b001c391802d0e7e00bc03f4053807601b40358cdd00a61ec44068187087220f2029c06d00de405c0d69014808b001c036807100de1b44376803f0c76140c287900f0dca0e5480b9237035a4054366403f800e01b403786d10bf21b5201dc0070de21f0c01d81871095001e0038795000e008c3a6803f0e320114075882d0ffe1444432403f807e001e0298006809703cc1244007800e012c386818d0e01012e0258513031a1eea03ac75906121d52025c513108d001e003806b00e23984003844d082240fc7e9804b010a1044003806d00e201ac7248e4b1c8601d42de84350f8e1e6c41b8817060e1e643b786750bd239043da82eb0ea101d62de8075109e11ec41b40858822001c042916700d601c47304085893a0efc1dd8d8e80eb1e9c41183090efd001e1808677000e35442e38455011a01b403880750f3620dc40188170f3219d428a85e910b21ed40e5875080eb0c0433b80071aa2171c22a808d010a01d432d808b0fe61444417408b80da01c4227847d0cea173c2f486c5031a1dcc3d187b51b8a0f9c39186d90eb10216036807100de1ebc414801d04923dcc2fc40078b8e001a03ac06d00de404403a87ab106e17e43c14075a02219b4036807100de113c2288cff0f35001e0aa83010ad6001c2dd405380a60c040038cd6809741747d7400780e201ac03785a71aa2001c682804b1a19001e6a883230b4e0234821841b043e001c056819080a7008c2e48439086e014c03a872c80a7014c01782470e7d014e07980450dfa00bc02940758f4620143be87b50c72180452f90bf0ebd014e0798517008a1e22025d05d1f61011e7dc8d50807700ec0178854808b34443da40418d92144c376403f8a26219201dc50f10c900b60c386cc8057098c03f400d80060032012c003062a10d4001820300361d24778400d80361f02001c02d004a003404f804b0b260fb42b7802b03ee000c13085a9125a0e748e940038056003421a809f004a00b40fb80030b5200a403281310a6e14ec01d4003805a11cc2c9804b013e0034015803d004619ec00181fb0ade38cc8828041005a15bc2398593009610d404f800d004a00f4011867b000638cc882803f005a15bc23985930096027c006802b007a008c33d80031c66441422a852f07da3b1c0f681f703f60afc110804507560eec4d182d5008e08dc0a8807504fe014c585810102d23bb2023c00d0b26012c016856f08e600f4011867b000638cc8828433048101162b7802d08e6164c025800d007a008c33d80031c66441421983e1010a0902020c08304fd00ae016800d013e0fb42b78593009600ac0ce802504c218548499105086a3bfc01fc065026200ee1be84fb17b500ae020812e8053369c0fd815a804b00340e08029004a00ac016c433013e22ba015c0f910590096012803d005211c4025856f071a02942998d6880530fb4025856f004a2b8c2c9800d013e00f41a8802906da00ac52b8ac70b1d00ae04f843301f222ba014c4730b6200340148047019500a601e800d07da012c2b7802515c6078c2c9819d005207dc6b49233005600b2014c04b03c6164c01e845f05bd009600683ed0b56441c01d8025005200fc09781ed001a361401d403f83de108a01dc3ed007e0114219803a808b169c2ae85930146338c09784f305a60b5c1cd403f8b5615742c983ed08660db401d80a30c2e455c097403b8b4e15742c991f1093a0b6c4d1400d801a00f4150402b8b26046c20d82e6801b00341f6802b05c604fa015c03d00960034219809f086a164c1f6856f007e3b1c1b685ab00761854045802b002e12e488581b6807700ec076403f813e00f4327803f020900ee76380d68057027c02585930ade1854048804b0c2a003404f8593007a0fb42b78ec701060ae400b808a801b011404f804b0b260fb42b7800d0c2a00ac01d81a30745035e1ba828680eb3814700850703b500ee03a859300960b9c0068615005600f404f83ed0ade105c2dd803b034e035a01dc2a1098d00ae025800d00ea00f42c9856f0056105c2dd803b05ce106c06bcfc9037900ee2b7800d082e00f42dd902f050a06f2006c075007a0ae420c82bf083a07cc10b81d700760154070802b06423b648148d5102e6046406b85f1001a064c0ca820d205e0842070c5a701c23d5c813800681c3164c4d14075807a057403a85a70b56041400a8567049901d60ae811b0b2600f41f6856f00ea11c46ff80e10b1d01d603a824c81c311c42b3409f813e070c01e8d6301c2046c174837081c3012c04f86150982038420d8a9c81c300f4025809f0c2a070c7f6834b05720ff4365409f8aba3f92045c4c7038a01d600a83c88097159403a8fef086a0384075807508660a7c14e82970516164c01e804b0cf611cc07f802d04ca06b40af82310142077c7a7820705a208e46df8479011612e404f42399f5e2d3c11c80650f8108e63e0906b20fd08c6025847301c203fc14e829f052e00f433d802d04ca057c6fb91a1009611cc07080ff053a)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0be8389039a1aac32a86210d0e007c0468301000e2f9481d80c719dd001e60d87e90036007c001808904a2001c60940d18176185c357409ba076026c063c40103c9030e18483ae816b0e4c01782bb180e23b40c38b7c813b143c879817c813701946e64093a1e6436203cc597017901a61e98dc08087365403488bb1ca500ee011803b0b8e00bc021814f22d61a5c3eb404380f2169c22190c51076444401d80e90b8e165c017856d0992126402181cf0c8a0d041a48f7908ce0f747a783a7062a026c0a383fb0856115c1cb80d302ca057c080823d1d96140409b8fd10d1901e601d85c7005e2dca021c1cf0b8e00bc1f080d123ed00ee01d80e90b8e00bc0118281218a010c21a858b00f245740fb80b506e2158c2ae84bf066610c406c86a7013a0c640618139074e214c23b839f0125030e017803b0502171c021858b086a457405a856303ee10c4862831901d2008c1b880d9066601e431f809381260a6416e8e1d02563a1a049c15f025e129470d812b1d09010e01d802301d2171c2b680430b4e024c0fb83670f9a030c7bc842b20fa0c0a061c043005e039c21d4093808600bc21d85d701cd01e62e381f903fa19e2021d0c51076444401d828103d20a24017843b01263d3c0218531024602ac14d85211d4607dc1b88419031604a403c40ab9092389a021c03b051200bc21d80931e9e4314264804303ee0dc420c81230186094405581571d8101e6715829b1bcd010e03c8042817313e407840798076171c1b38557078a07e426c90c50832048c6ef4043805e10ea01dc5c70a7a031c2e3853d0172411484580b900f2171c29e802f072e00ec021843a8077444401180e901261f54238803b090902e62e38821028a452426c853701d200bc021843b0ef2477405c816f2271010e2e385370a7a4314410804309b2158c074802f0b4210c40ae83dd1a7605640af81010805057e1898757031a144c3c8415d8b8e208401791f882ab063412441458b8e14dc8e881448087171c1038043041105162e3853d0a6e0ef40178145097214b20a2c02f0b8e14f41a2843b073e214c074863f218a008c0aa81450d4e04e41d34155805e0d1421d858b06924444011843107f20b84393818a81cf039c6754151953a0a140e1902f0655053e053849e815f02bc3eb413f827e053c616413f85620ad4645813f151e244c0a88c5702aa426c2e3813082ab0ad4645837f027d054615a8c8b0bae0ad464581c3027f04fc4e3414f8a22324a09fc5131925048686e81211f66070c5ca4121829e09245ce813f08fe2e3c23e8b910b4e11e40908b9b1f66006c5ca859305fa340411786a31b7d04fe0908285173604fc5cb8b9d0afa053c12481d50d02146c1e38538807b171c1428213007a419c89c41219f662e545cc812121b5053e0178824827f2e6486d850f0f7d04be124807f003a03cc40a40c38206062c1af8f531bc1001e00380c28163001c05840bf800e02fa062c0070189046e0038e368233001c22c4105800e09ea07fc0070bdd03f600385f281f3001c2f640e1800e076206bc0071fc1032e011824704d2032c0d88b13139640ac287851b163a17545bd40cb8046032c35581cc81971884123850f0c222c7205ec43f00061102054c33d06720fca052c989031a273204fc18303022ea2048c181121d022e1f283d0810b30dc2888ca480fb008c51f4075803e166c35586210c222d2c038c511164901b65ff8bb10ce601c403682bb195101b60388cb309fe01b40118a670a2e274c287854316d101c603a8c8100e2317c0118a67218a288c5724071976210e40384075886e2ec4038c18d194101be0798efa80db145461e406b885245a2034cd95044a08a47674053885e048a023c3971de501160758160808302f41b2867f19e500ee1a2837109b223541a0807d0151001e003850f00761aac020403b8046353c0224007800e00ec00d804700da01bc43480fd0d56353c0294047800e007c02386910d5a167a023c075072a011c0358007003612f480b81e7000e007c038806f1f9a039c7744047800e006c03a83950b2e01a4036807100de0214259853f0a8a151c0ee86ab0c42353c337808b0ada0aec80b8047035a0acc1a0845113d20bec152809112421c82048c0230e69022e01d806f10b246fc3c44085800e006c03a839500e201bc286851b010a216404586ab01f9022e01d806d00de353c2fc8788810b130c0034075807601c4037900f10b2144c288802f0e3a200c4278a8f030e1bd2035c5110fe901160be87b50f1d00ee020803b0d550106003803f803e167a01dcd4f004601d2003c03f00461c8c003803b008217fc3118d81218a1d62020c03f00461c8c035800701de01b40a7403f8302001a016c6331fa9001e0038041005a001c37a81810f8d00b601f802d008a06043d740758e461ed43b9402d808a00ec0168075011600bc042408b80da01c4417879908a62044219881c810b01b4038850f10561e6421c880c80eb00ec003806d00d619d42f285e9005e01d4287814f0872008c6e8407580da01bc3dd80538bf21e3a01fc02d000e01b403881830dea1b8c22786750bd200fa016c02d0f36001c01686f5005a00ec04280530872213a029c02d00da01ac40b80750c7a152c66e805280eb00b403a4085805a061c3e340758f6a014e0118750805b) (ReplayFast.packedGroup 6 0x1f450d8059000e01d421a84370242083c28b81ad1312225401e408180e201f45528b9f0046286c1468059087201c403e8aa517520e14582407d80fa020402c80230076298a03ec023010201f403889f880fb002402c8075010a02242e38f3d010201f2044c085057e016403a84e90426018c142853b22c90216040851700462532040c0850a2e0224251806d00b2026c146830b01ce2c3421a8080813701c405240898112026c02c843901a60162044c09b00e20164065803b0112031462e40cb80e201b40738ade818b0164079809b086e40dc04040a58112016204dc517010b01b402c8085014a026c01280e7031a431456f409b831a0294042809b00da01d463d882700e22b7c1bb828d022e35d43ed862b0c5e17643008007091a188426f86c70c923dec8278add063e30d409580c506c10296052808580b2021406584371385032e036808500e22594185828d00b235d421c862b062226da042c09b00ea11bc03682a3010a032c28780e281971a94042c06d01960212073c18d0616209c1248a2322fa03cc30f862105523cbc323904f1b7a0c7c12c816b076e038606080b081a700ec64d40cb80ea0c0423784f51691026e01d805880e3431402cc06d00b2006c04d8513013601d406980e101962d2454780708197038403a80d300b20734355862101ce184418d81ad01d6009c17e80ca81cf038401180d3013601d45318a8f21ed0386287809a81a725d44c48059039a1ad42f58fd501821c243548f2f1fd205ac2ea824f0136147c06b409b813601640e686b50bd61aa479786b109ee1aac6a7862100ca0afc2ba8075028e2eb45a589cf1faa17547f4816b04e609d41db802301c205f41118610811f1844147808e8137034c6528075013611cc87d8023175a038e03a8301169613d40be409b81c6034c0738b49004601640e686ab0caa1884343806500ea282404d8b3281cf038c06989191691038e02c81cd0d6a17ac3548f2f0d6213dc3558d4f0c42019415f857500ea051c5d68fd50baa3fa4060816b04e2093c1db80e1041628040d686110046038a070c309237e0be42a38295052604dc2fe85fb09220384275852681c7034c02c806500ea298c50d8555147d034e02c854100e9034668486b50bd61aa479786ab1a9e381c8248fe91faa17540b8825501820edc67040cb80b201d400f8ca51a12411c8d586ab01d606b46a7816121e9031e115861c817f46ac905405980b201d418e8ca7151e2742048c33b000d023e35a85eb0d56353c7ea8725237d01d603a8006811300ec570407580ea02440448181175d022603a80890302023c0178baa811309bc03a808901de13fc80581811609022603a80230302286a03ac0890122247c01188930036433448d851710fe023c137921d050a06b455f807481130244044890f123e247404780bf1236145c28a83ad10fe07ac47a40bf805e023a044c0890866023a044c091123e008c449808920762402048c08f086e024421c80c70302240405f8a23218a22a2063c08f086e024421c80bf0242288c8628aa4812302445cf40bf8046286c0c08892811f023c33e8181011d027e06080d6811f027c467408981de03cc4804081807631f202fc97f108a312a01ac2bf003500c60118a788043137424880ff0236015c1624011818205ac06b400980be00c40108011001216d42db85af0ad615bc2b881fb0176179c403808103ea06fc00485b7048a16d42b685af0ad6156c68b8d1f1a4a38e4268822d13c100c600f8035006211e428d83cd002216d42db856f0ae2179c1d940358042004400485b50b6e15bc2b880bb03f6179c04780811a3e38e468b81f51a36092c01a40818ade15c40844031895e008400885b50b6e16bc25880cf03f603446af8374804312bc2b6856b0ade00841ec80071b4a0d346cd801f027500462b7856d002215ac010808106990046008803081030f6422040118022001a02fc0090b5e14da018c0210ada15ac2b784af07b20d3467680e3003e33ea010c0091f89004602f8dcb010233c2004d2490ada15ac00482850239002601885b50b6e16bc2b7857103c62db400480110042006491f918d021a156a018c03103fa3672018cdcb011235cc044856b0196031c09880d3035a081432184e301ce0b5400488cb19e200c46e78dad1b8e14c412b8177017e370a073c56b019604c427180890512031c06981ad040a190c2a6855305ce373c32b833481a736740fb8d608197032c00f8d6703ee3692065c089035a081432180651b95031e142856d0ad615c400c85df0e9e359a044c1f11b39010623e8040800f032c0038089061d001e00380d2816b0c2c3158d74800f001c05a803b162102d606380b506161ea4076850f01ce008c0be827f042a2c72073c50f030223aa05ac08901da2e0c003803b01da02d406cc50f0a1502d606580d3018e001c01d806301da146c2878abb016a2dea069cc1b011206ea065d0c5000d031e003803b0eb902d61858cf90d821b0c31086011171022601d8007816a001c09a80cb0035001e0448007018e0afc01180d30a26043c4a240d3821e05f2063c01b0169022600380ed017a0542003c0b50036008c0e686ab0d521acc79785d106f20e243a5850f0fd2301460d817d000e23ac1c08be5000609448c4847f1b4605ec25389a704b6061408240078036)) (q (ReplayFast.packedGroup 6 0x9c02d80351129016e06280310106016c10f840f00e1016e018801b00be020c1a3833f00ee1f9c013808d0602009406281df04ce102c1734027818a017c0188083067e0d1c00d808f0fce009c10e81a104363f0c0d480ad24620b9c30a805a804f291406b80310866009c02f8083067e02b4471801b03be0d1c04787e7018a01a403a80cb05ce09b409940698062017c06b8433004e02b42508d5e804f00c400d805f01060d1c19f808f0fce036406b80c5148a0734355862100060f640778611063606b407580690faa030c0368079131a009c4f140c381ae006c03285ad14f6056a03cc03101ae036400d81cd0866000c522805f01060d1c19f808f0fce031435484b3098e01d403c80c3007901a62e581ab026646a403440ef80be0f64522801b0046000c50f802714f1023e04780d681b32914001804480f300c4522808300be0d1c06280d700360cfc3f38075007a078c0e686a90866044403c40758b4e0fbc42d807514aa04f407840d7948a000c7058513148a000c018876d004a3e2a068d07d00790316062805f0b960f6429a805f0006291400d85910b26001c28d8d5f08f2075413b40c58036164c3b640c382363242041c0310036017c0418de501d60094522800300ca030c7dd804481071db402f800707b224dc05d8082813b0fbc01e408f9af2017e02f80310b4e165c0478093804a022421f408f948a26c202fc597057600f4018801b039a008c00189b1211200943d2805f0a222efc0478b5a80bf006c0e68003021630aa01fc06d006b006c0328028806300c404e80928063031401890f30db6024c0188003006a0c042378b370ece00fc0bf86aa806b000c0118035159e017c0e640c58062000c1ed409d8a8201ea049c09321e600c2049c0930b2e0aec090809d0492061c85d409d805e024a047c6ab0c42023a049c093006101e60018ba10f162d02018c09d0046000c03c8031143e006c84480c507b2009c50640c58006008c1194079813a01ec04e8023005e01e403f4031804605f488b809d000601ec018409d8046000c04e802f01860a140cb908881870274017802312a902760118003013a2834011854102fa144c4a0409d8046000c04e80310a82434204ec0230006027450f8541219d02762ba802300fe000c18491890b3a38544268f330d561ad423c8483090200f40c78d4f0bd611a47ea824f148a1cf452d80d70dd2089c2ed405f800631c40908a4f00be241203cc17d0a26434c0c3894280bf0ea459b401f803e000c844805f2356109c5ad404592a62d6a013c5cb0251000e28a8002801b003c01e40038006143c5c48003108a006c00f8d090d6a17ac3548f2f0006009c2648597021e0034110850f0ff630bc5968fe91faa1754246848b01820432013c01b0046027401381ad000614540e686ab0c4228f43088b22804f073435586550006165c0038027007a45c4090804505fe1454614884d164501160e686ab0caa001c013803d22e20484011810f00060dd41808d4f0c42171428a8a3d1852030c5914027821e000c1ba8301018a01e2001c00701b2006c0e686ab1a9e1884032810f004e143c0018045168600945328b3906761352001c0d10a1e009c06c82a3003607343558621021e230c48a831b0006350a068c50f01b2006c0e686ab0d6a043c0688003070204dc63c40d181b2143c013801b039a1aac3108fe31685009e28780ef01b2006c0e686ab0c42043c0139007063604ea013c0ef003607343558655000e3fdc09a80d90c42019408780eb004e18440a3402781d60344077810f035a009c49d40d181de006c0e686ab0caa001c7fb813501b2353c3108065021e08840a280eb0a1e051c02286110dd606bc06888d6828f2ce409d800f066613520a2c0ef0036073435580d90c42043c803831b0a1e04ee53288c2826f2ce40a4812081df0364287801b039a1aac31080ef063607fa077c0ef01b104d606c801b039a1aac31086a9007a04d430881370996046a09bc01b039a1aac31080d9026a353c08780450caa001c01e9171026e006c0e686ab01b204d43108fe2826f043c28789090006245209ac10f0036073409a8003007a143c5a1810b16d104d600d81cd0d561954003803d22e2143c59c4129839a1ad42f58fd522061752091c383007904762f1803c823715e4177410f8992043c310801b039a145c0118d3d0a1e25544f5808f12f9043e355803e821b093c06b410b8d5219942104105857e01741fa4101866e001a076cbc101da04046678b5d02160a3c0828c8f09da15fc3a385c304e21b0436386211a9e052430891bf126206b4105822314022782082ccb916ba040401e8433072231ba080c101030224c2080c1411782169c0448cb881ff03d43c2402d805a381a078c469047604e2076c02314ed019e0038fbd00ce10fa074c30119b5039e041800681c723cc28a891081a72ac401d80d317490116308831b035a0112069cab1148a233400d802300ca28640778fbb1605002600483048197002420440c58012052a052c0090579026e00485be80b7002402d40898012168a042c0090cb1020600489b480fb002479e40678012019a03ac0090bc101c600481a680db00242b440598b0e337a01ec059007601f45d5803d000e01f4090833b00e22a945828291004645b450d403d80fa2eac03680810046) (ReplayFast.packedGroup 6 0x38a009c02f0025006e02780d88027006c009843b007a01746e480431d55017677e8eff00e23aac77a841900870494740403d8046377c683872f00ce1bfa01bc18d0051006e06180e2802b023407488948027004c0928eaa8027008c003801302123a02009c013002a01d425480b7000e008c6ef80b9006e036c0688e710a11005600a801306d2001c0658023017a155c04484d91bbe400c0da81128027006c0098d531f6e3bc200dc0bb08de001c01180131aa6028406680f706021d5c6c180970431005600380b70105004e3ec8007062a0054543801301923bc400d8ef4802b0c5405d846f000e008c01e8dc9019e03dc7a78ce30602005402180dc807b02ec2378007016e032c011805d0c2e26b482c80a301b6037c6e080f70d2a440401e405d8176239405d805c80871d5c10e804280bb0c5405b80cb1b8204e406e823507160172047c08f047e289a04bc09709b5012e025801d00fe0bdc124405d820a017456540e588f6121c01440978372025a042cafb055a021200dc20101221d6a007c00f0035038e7c6801a81b30e8400d406380c6006a06bc8e90035032e2e4801a818b168400d40c38b16006a05fc589003502f61b3801a80ef133c03b40ad81662412047c6f7234500c600d82ed0d4e1914018406d8b8e006a01dc0a3015a0eec047402980362eec2e3803b197642fc0118cc315da01fc25b828d017a017c644818112560074135802913b60fa403640bd84920244124807f009635b205bc437003502d6176801a8167060409040a9a18a006a053c28f051a2a6a052c0911ad9025e0a6911e812702a445e404b809601fa047ca1700c9020602f894722d20db203ace0d00ea3bfa03bc4cd1f7d01d603c8efc80cf019c70640738426006a017c03b003700bc00d406d807e1152035c57f0b8611e4243811c805b1d1c0168479090e04b408e4065813a020202dc1011ebd00f602d91510079017e02f84350035017e21a802f805e0aec03b404d80e61f4a024c3c100c900ce74d8e9d088e39ea018c06b0079009e048845c804b38bc3428df8803301e47a94007887200c2001c0030076000c21c81c90006009c00385890032008c012835122360f52013c0030b8e42fc001800708720d1c207804d086a1a5c1dc80810046012400983c700660744013805f06e5009e0a18857004e2234448889f110a112c0be402781c6009c45588a71a1622c2013c28d00b218ac31886210b9a36047b38beb1255000e03a806d0006001c3d480268103011c0914075868a006a019c4f10a6226a2012c3b909d20202003c00700ea0d140128026800f171c21a803b0126023c1e38333004600cc04b8007143e29e403f8a5b0616447408b89230d85001e00380d3031a320a003c0071786063465d4007822e0a340528bb323d202d4317862109be00ac0958006814b045c14682bf0eb6488a04bc01f027e0da404b8bc9031a32fa04bc097176a01fc0c08117124a21b422a83e2812f0afc05984ef051a2c32049d0c5011e024c04b803b014a063455440a5803e024a04bc03b003e2b9a049c08f218a2ba40c68aaa811f10e4017807580ea007c0014083887a172421e851906cd001e1b0800680f70d8c003406180c2001a03cc35f000d01c61ac800680cf0d7400340658886064202fc4431f5d00f61da803c80b70e1c01e404f88d200f2023c465007900fe2d3803c806f0c9c0234035814e039200bc32f0149003e2e3803b019e00cc00781fd06ce156430b84851361003e01985c7019e185c21c8f4f0176003c00b8035081a418c89c403585c644e2018c02f003500a62c380b68037006c2878002804b0aec03d401b8052006c03d82bb003700fc032802900b600c401a8309003601e402f401b809e00f4018805b006a0c2400d88a1006e10cc012404f80b6013c0c0805e809f006c2d38093005100fe28a8002804b023c01f401b809e006c15d804f004a006a027c05b009e00fc033818700bd019e041803d00b600c423483010576019c01a84f50a15013e041803d0b4e022401a850b0062016c184805f010600f40278071029203fc331812d1bd63e5c01b408f830e016a041c50b009e0e4401a4079842a142a001c00301d901de001809680eb000c09840718006104a036c00304b901a6001896280cf000c3e040658006314202fc0031271016e0018bca809f000c63b403f8006330201bc003193100d60018b668063000c66a40298006050415d8024804f000c8534025800624e401781831981007e27d800680370504001c031004a006c1ba85d7004a000c39b802500360dd40188471003e172c1ec82530062009400d83750046101c099816d003e1774542401b804e006c0328023003e009401880291509009e00d8027003e00940118399006a008c013801f08c20a740cf804f01f61db42c9803e806b009c01880351bca1db201ac01f1361009e0d6801f0062006c0328027006e016c26c85d3129202fc01a405b80360734355862100ca06b4018859709ae016c152828b0052185421f405b804e00d201bc027003607343558621035a03ac1558035803e0b0a013c01b039a1aac3108031035a0094011803701d60aac36f401f804a009c1ba81c3035a008c00f40278036165c0e380bc804b017c0188597004e0094180808d00b636c412181f903ee00d4033405b80be))) (q (q (ReplayFast.packedGroup 6 0xe2002c0bf01520c540198063038e022429480168007003c0548009004e153c28d8063006d00060018001004200a40078009015200b42a7851b00c6145c0154003815200240078001004a000c4288aef01e606340cc8006800700f40128009001e000400191730ca215cc287886d02d60edc12780c100aa16cc07c400380120a3400081b10016000c00289ae8007002c018800f004a0c2c0488011062a36ac00d8089092e000a005c009036206b400780250616004418a803f006a002c1ab403f80020024388897b01e606340bc8006804b00240008cc9004a2bda001c003009500ee001812e8073000c12440378006436201ac06d00f900ce00190d68063000c1a6402d80062b42015c003137900a60018c6a804f000c5674021800631d200ec00318f100660018c708023000c00e8019069a00240848011016603d404880771d1d004600e8019001e02a4008800901e61454453800d11fd00460018010803b000c00c8009015a007447c8005051a02a4456401d8302003a003d037000d006600188af07b202dc55f80530212039c25d80188023143c008400f801e00740048003024202a45c2850f155a0a34511802101a5007600e8991002b000c23a80148043000c09080571ad9007e85282b6803b003c00e850f1711007628a800f978601b43d9800f132200742368abf026600d43f0401d80062ecc007899102421cdc020801a801f420c5df4001801200841468001003a009c00184b5051a007c28b800f1382006c04d80950491007601080090052000c090801d18b202dc0aa402980020084004802581e60a34052401f8006007409040018006008401780090002048400e8c7080030024010802f004a00046488bc3016e00da000c00900de00bc00080a9003d00962c2828d07ca045c18881068043000c054802f007a2bcc0048acf000201bc00fc6c10eb633e200ec0010a9d002600e8009031a01fa004c02f00120f6455f805d0027014c0094009800600bc00480a9062a0d340478f048027000c05b80e706d212ec0098019823e006200ed0cf0006048400f807f005e287c00e8063144e146c17280d300ae060c444801b08fa3e0200fc003015227c40908a27016e071c0698a1500b6196c31483eb140900761e38072803700fc00d400f800602cc486400d86163dec30f86211e5e18a4323904f1b7a47a418f8001076e093c0ba80c100422f4a004c0030125001e7bd86210c8e187c3148f2f23d20aa46de904f061604541db825901c20c7a001c0a9000e017c001818d01a5000e00e80031b9202ec003818d030600a423981630602003a001c01f003a002420c84150006062c01886a70b2a00cc09580248013017c00e801f00ba001c18a818d0306034c006802908e60024040847b243d00a645a88db1136228a006c087003e017c157800700ba0074004847b08e602040554009804600fc01d811d00ca00340a9800901ad007600e801f800e128c02f916b1f22053c03680ae803300640218102803b001c00f801d005238940958e9280531294021812b1c4d0066081801903150076036801c803f01b420c80e7003b014c29e4007803a001c189401d80be008c00e80d3000e322400f807e803b00ac003801d062a017c011802900fe00b401c80eb001a126c0728f0a80731e1418d812d0c3e3cbc035402d80063c32015c00704be001c01591ad003a00a42bf8039005a011c2bf83e901ca18242e186070d85011e1388029003a047409691e50bd21b1c87385c080732a9c5808d75023a1f2c315402b80be126c04e804722d611e41518315005215fc2e186c10c4200ac075812506da19146a98eb900323ad200fc01f00c6146c2a7802f00be00f456b401f800e007c017805f0fda001c287801f80be0634643401181662422002c10122d9000628d8063005e02a40288023084a007c27182bf000216f41608ec30c8a3c7a000c01100020014146862b009e015c02f8121051a45b2002c011000a146c01c85d90d8e2c3c090805f000e034c4358063131500e6008803880af017c048812080730a343108f7b0072017c027cd7501a500e607981208023007c2718057000a000429185250afa0c2c00891e900e2191c32486210c0642c47bd84d3024e01ea00fc001051a007c7b0835b00cd007e0028001051a146c00f812101220a8c031804f1ad9007e000801f096a0a342be805f01a613ac34585d900b1001628b80018a3a00040178bbe800300bc185828d0a3600047b086010c920c7c036831680030a344fa857d0a4a148c000805709ca001428e80c716b5001614682a510da45cc328861f02d609d4808845b083e0634058844507ce408459b805f1681000628d8001005e018c4c64001851a14942be830b007201540008005013225cc4368601036619242fb8279063d00e6185828d0a4614942be80111ec247a427281d309c601d40ba80710c8e1924310869f0c060a9c85880d5007206cc30280fd02320184192807a80e301c418f40759e4a01c60b3809e8023176430086c70c92170c008831e80cf12d4146830b0afa0b1c31784f709d5004e0428012806300c4009405d818a004a029c1fd0025005e2b0801709d1013e079894280873a5c03c8de0802f005c8f8403d802602d42648051002602d4287851515922ab40e3818d15d5004e054801300a6) (ReplayFast.packedGroup 2 0x1340cd40058002000c00880090122001403185290a5606240d6916e800b003c002800301220024003818d0075001e0548091016e001c0d880f3001a3dc428783e515b5001e054809101e6007c0068625011601a2002c0030012024405480a722d9000e000801100060064287801c8007003c0018005031a)) (q (ReplayFast.packedGroup 1 0x3cc8bd8045061206940c688d11f15000600080bf00160f640098abe801726c4003c0110602006c00080a900c60a1400a85290a56012427480890312) (ReplayFast.packedGroup 0 0x8c0178009001e000c00280070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26640 : (runProg 6 (evenMask 217) (s26640,get4 s26640 0) p26640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h35 h46 h54 h64 h76 h79 h84 h93 h96 h99 h100 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4548,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5323 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2145,(R Z5687 u100 100),Z2145,Z2145⟩,⟨Z3456,(R Z6816 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z269,Z4931,Z269,Z269⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5413 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2409,(R Z5795 u127 127),Z2409,Z2409⟩,⟨Z3760,(R (R (R Z7130 u28 28) u35 35) u99 99),Z3760,Z3760⟩⟩,⟨⟨Z485,Z5013,Z485,Z485⟩,⟨(R u126 Z1546 126),(R (R Z5511 u93 93) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6040,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨(R Z4203 u96 96),(R (R (R Z7753 u28 28) u35 35) u99 99),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R Z5235 u96 96) u100 100),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1920 u117 117),(R Z5598 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),(R Z6456 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4388 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5347 u96 96),Z1076,Z1076⟩,⟨(R (R Z2210 u35 35) u44 44),Z5711,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3564,(R (R Z6856 u35 35) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z321 71),(R Z4952 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1282 u93 93),(R Z5433 u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5822 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3837,(R Z7217 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z543 u76 76),(R Z5035 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1659,Z1659⟩,⟨Z2840,Z6128,Z2840,Z2840⟩,⟨(R Z4259 u93 93),(R Z7840 u116 116),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5256 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z5619 u96 96),Z1963,Z1963⟩,⟨(R u108 Z3107 108),(R Z6548 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u118 118),Z5366,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5736,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3610,(R Z6922 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4973 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1358,Z5454,Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R Z5848 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3882,(R (R Z7275 u35 35) u99 99),Z3882,Z3882⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5194 u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1744,(R Z5553 u93 93),Z1744,Z1744⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4292⟩,⟨⟨(R u84 Z902 84),(R Z5276 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2019 71),(R Z5641 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6632 u35 35) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4704,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1163 71),(R Z5389 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2347,Z5768,Z2347,Z2347⟩,⟨Z3713,(R (R Z7016 u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z424 65),(R Z4993 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5482,Z1390,Z1390⟩,⟨Z2613,Z5976,Z2613,Z2613⟩,⟨Z4084,(R Z7658 u116 116),Z4084,Z4084⟩⟩,⟨⟨Z703,Z5212,Z703,Z703⟩,⟨(R (R Z1840 u35 35) u44 44),(R (R Z5577 u93 93) u117 117),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u121 Z2960 121),(R (R Z6374 u35 35) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4334⟩,⟨⟨(R u84 Z950 84),Z5301,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2078 u100 100),(R Z5666 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3372,(R (R Z6741 u35 35) u99 99),Z3372,Z3372⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4561,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5332 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5692 u100 100) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3498,(R Z6839 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z290,(R Z4939 u96 96),Z290,Z290⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5420 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2415,(R Z5801 u127 127),Z2415,Z2415⟩,⟨Z3789,(R (R Z7145 u35 35) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R Z489 u76 76),(R Z5017 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1557,(R (R Z5515 u93 93) u96 96),Z1557,Z1557⟩,⟨(R u54 Z2729 54),Z6068,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4221,(R (R Z7777 u35 35) u99 99),Z4221,Z4221⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5239 u96 96),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1924,(R (R Z5604 u96 96) u117 117),Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z6476,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4623,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5352 u100 100),Z1082,Z1082⟩,⟨(R u108 Z2219 108),(R Z5716 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3572,(R (R (R Z6867 u35 35) u99 99) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z328 71),Z4958,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5437 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2485 108),(R Z5827 u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3858,(R Z7249 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5040,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u65 Z1694 65),(R Z5536 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2857 120),Z6148,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4268 u100 100)⟩,⟨⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u118 118),(R Z5625 u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3195 126),Z6570,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4436 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5372 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2313,Z5741,Z2313,Z2313⟩,⟨Z3616,Z6929,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4979 u96 96) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5460 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,(R Z5856 u127 127),Z2560,Z2560⟩,⟨Z4055,(R (R (R Z7355 u28 28) u35 35) u99 99),Z4055,Z4055⟩⟩,⟨⟨(R u16 Z653 16),Z5198,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1757,(R Z5560 u93 93),Z1757,Z1757⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5281 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2041,(R (R Z5646 u96 96) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3302 126),(R (R Z6644 u35 35) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z4719 u117 117) u127 127),Z194,Z194⟩,⟨(R u71 Z1171 71),Z5397,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2384 126),(R Z5773 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3719,(R Z7043 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z436,(R Z4997 u100 100),Z436,Z436⟩,⟨(R u84 Z1422 84),Z5489,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2635,(R Z5992 u28 28),Z2635,Z2635⟩,⟨Z4103,(R Z7676 u116 116),Z4103,Z4103⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5217,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1876,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6400,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4356 u117 117)⟩,⟨⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R u57 Z2095 57),(R (R Z5671 u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R Z6746 u116 116),Z3385,Z3385⟩,(R (R Z4497 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4575 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5339 u93 93) u127 127),Z1044,Z1044⟩,⟨(R u108 Z2166 108),(R (R Z5697 u100 100) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3505,(R Z6845 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z295,Z4943,Z295,Z295⟩,⟨(R u57 Z1248 57),(R Z5424 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,(R Z5806 u127 127),Z2425,Z2425⟩,⟨Z3805,(R (R Z7152 u35 35) u99 99),Z3805,Z3805⟩⟩,⟨⟨Z493,Z5023,Z493,Z493⟩,⟨Z1579,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1579,Z1579⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6092,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4233,(R (R Z7797 u35 35) u99 99),Z4233,Z4233⟩⟩,⟨⟨Z811,(R (R Z5246 u96 96) u127 127),Z811,Z811⟩,⟨(R u54 Z1934 54),(R Z5609 u96 96),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3059 121),(R (R Z6508 u35 35) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4636 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R Z5356 u100 100),Z1103,Z1103⟩,⟨(R Z2241 u99 99),Z5723,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3578,(R Z6883 u116 116),Z3578,Z3578⟩⟩,⟨⟨Z334,(R Z4962 u117 117),Z334,Z334⟩,⟨Z1326,(R Z5443 u100 100),Z1326,Z1326⟩,⟨(R Z2504 u80 80),(R (R Z5834 u117 117) u127 127),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3862,(R Z7256 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨(R Z1706 u99 99),(R (R Z5541 u93 93) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 Z2914 120),Z6180,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4280⟩,⟨⟨Z882,(R Z5264 u117 117),Z882,Z882⟩,⟨(R u7 Z1987 7),(R (R Z5631 u96 96) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),Z6580,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨Z88,Z4673,Z88,Z88⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5748 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,(R (R Z6975 u35 35) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z370 71),(R Z4984 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,Z5468,Z1370,Z1370⟩,⟨Z2576,(R Z5864 u117 117),Z2576,Z2576⟩,⟨(R Z4067 u93 93),(R Z7537 u116 116),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z683,Z5202,Z683,Z683⟩,⟨(R Z1761 u100 100),(R Z5566 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2952 121),(R (R Z6268 u35 35) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4311 u127 127)⟩,⟨⟨Z917,Z5290,Z917,Z917⟩,⟨(R Z2055 u56 56),(R Z5653 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3319,(R (R Z6652 u35 35) u99 99),Z3319,Z3319⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4921,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5402 u127 127),Z1182,Z1182⟩,⟨(R u126 Z2391 126),(R Z5778 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3737,(R Z7051 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z453 12),Z5002,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5495 u117 117),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6002 u35 35) u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4115,(R (R (R Z7734 u28 28) u35 35) u99 99),Z4115,Z4115⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5223 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R (R Z5589 u96 96) u100 100),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6416,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4368 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z5314 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2117 121),(R Z5675 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z6761,Z3424,Z3424⟩,(R (R Z4510 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u117 117),(R Z5343 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2177 108),(R (R Z5703 u100 100) u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3545,Z6850,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z303 7),Z4947,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1270 121),(R Z5429 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2438,(R Z5812 u117 117),Z2438,Z2438⟩,⟨Z3825,Z7158,Z3825,Z3825⟩⟩,⟨⟨Z519,Z5029,Z519,Z519⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5525 u93 93) u100 100),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6116,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4247,(R (R Z7822 u35 35) u99 99),Z4247,Z4247⟩⟩,⟨⟨(R u65 Z840 65),(R Z5251 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,(R (R Z5613 u96 96) u117 117),Z1952,Z1952⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6536 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4648 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5361 u100 100),Z1114,Z1114⟩,⟨(R u108 Z2280 108),(R Z5728 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3593,(R (R Z6894 u35 35) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z338 7),(R Z4968 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1338,(R Z5448 u100 100),Z1338,Z1338⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3868,(R Z7263 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z623,(R Z5052 u117 117),Z623,Z623⟩,⟨Z1724,(R (R Z5547 u93 93) u117 117),Z1724,Z1724⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6200,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4285⟩,⟨⟨(R u84 Z894 84),Z5270,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2007 71),(R Z5636 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),(R Z6596 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z5383,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2342,(R Z5760 u127 127),Z2342,Z2342⟩,⟨Z3689,(R Z6995 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z415 65),(R Z4989 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5476,Z1381,Z1381⟩,⟨(R (R Z2607 u116 116) u118 118),Z5958,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R Z4074 u100 100),(R Z7633 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R Z699 u80 80),(R Z5208 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1830,(R (R Z5571 u93 93) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2956 121),Z6292,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4319 u96 96)⟩,⟨⟨Z943,(R Z5294 u117 117),Z943,Z943⟩,⟨(R u120 Z2070 120),(R (R Z5659 u100 100) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3339,Z6708,Z3339,Z3339⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5407 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2401,(R (R Z5785 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3754,Z7062,Z3754,Z3754⟩⟩,⟨⟨Z473,Z5006,Z473,Z473⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5505 u117 117) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2668,Z6020,Z2668,Z2668⟩,⟨Z4192,(R Z7743 u28 28),Z4192,Z4192⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5229 u93 93),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1899,(R (R Z5593 u96 96) u100 100),Z1899,Z1899⟩,⟨(R u57 Z3021 57),Z6432,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u84 Z1008 84),Z5319,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2125 121),(R Z5680 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,(R Z6777 u116 116),Z3443,Z3443⟩,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4551 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5326 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5688 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3458,(R (R Z6822 u35 35) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z270,(R Z4933 u117 117),Z270,Z270⟩,⟨(R u84 Z1220 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2411,Z5796,Z2411,Z2411⟩,⟨Z3762,(R (R Z7135 u28 28) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R Z5512 u93 93) u96 96),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u54 Z2722 54),Z6052,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R Z4204 u96 96),(R Z7754 u28 28),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z5236 u96 96),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1921 u117 117),(R Z5601 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3032 57),Z6460,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4619 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5348 u96 96) u117 117),Z1077,Z1077⟩,⟨(R Z2212 u44 44),Z5712,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3566,(R (R Z6863 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z322 71),(R Z4953 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,(R Z5434 u96 96),Z1288,Z1288⟩,⟨Z2454,Z5823,Z2454,Z2454⟩,⟨Z3840,(R (R Z7220 u35 35) u99 99),Z3840,Z3840⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5036,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5532 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2842,Z6136,Z2842,Z2842⟩,(R Z4263 u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5257 u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u118 118),(R (R Z5621 u96 96) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u108 Z3116 108),(R Z6560 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4655,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u118 118),Z5367,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2295,(R Z5737 u127 127),Z2295,Z2295⟩,⟨Z3613,Z6923,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4975 u93 93) u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨(R u121 Z2547 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3883,(R (R (R Z7276 u35 35) u99 99) u116 116),Z3883,Z3883⟩⟩,⟨⟨(R Z650 u93 93),(R Z5195 u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,(R (R Z5555 u93 93) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2941 57),Z6240,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4295⟩,⟨⟨(R u84 Z903 84),Z5277,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2023 71),(R (R Z5642 u96 96) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6634 u35 35) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4707 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),Z5391,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2377 126),Z5769,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3715,(R Z7025 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z427 65),(R Z4994 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5483,Z1391,Z1391⟩,⟨Z2620,Z5980,Z2620,Z2620⟩,⟨Z4091,Z7659,Z4091,Z4091⟩⟩,⟨⟨(R Z704 u80 80),Z5213,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5579 u93 93),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u121 Z2961 121),(R (R Z6376 u35 35) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4336⟩,⟨⟨(R u84 Z952 84),(R Z5302 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,(R Z5667 u100 100),Z2083,Z2083⟩,⟨Z3373,Z6742,Z3373,Z3373⟩,(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5333 u93 93),Z1023,Z1023⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5693 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3500,(R Z6840 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z292,(R Z4940 u100 100),Z292,Z292⟩,⟨Z1235,(R Z5421 u93 93),Z1235,Z1235⟩,⟨Z2418,Z5802,Z2418,Z2418⟩,⟨Z3792,Z7146,Z3792,Z3792⟩⟩,⟨⟨(R Z490 u76 76),Z5019,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1560,(R (R Z5516 u93 93) u96 96),Z1560,Z1560⟩,⟨Z2735,(R (R Z6076 u35 35) u99 99),Z2735,Z2735⟩,⟨Z4224,(R (R Z7779 u35 35) u99 99),Z4224,Z4224⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5240 u96 96),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1925,(R Z5606 u96 96),Z1925,Z1925⟩,⟨(R u121 Z3047 121),Z6484,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1083 54),(R Z5353 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 Z2221 108),Z5719,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3574,(R (R Z6868 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z329 71),Z4959,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5438 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2486 108),Z5830,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3859,(R (R (R Z7250 u28 28) u35 35) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z5041 u127 127),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R u65 Z1695 65),(R Z5537 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2858 120),(R Z6162 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4272⟩,⟨⟨Z859,Z5261,Z859,Z859⟩,⟨Z1977,(R Z5626 u96 96),Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6572,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4667,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5374,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5742 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3619,Z6931,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z364 71),(R Z4981 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),(R Z5463 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u54 Z2567 54),(R Z5858 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z4056,(R (R Z7363 u35 35) u99 99),Z4056,Z4056⟩⟩,⟨⟨(R u16 Z654 16),Z5199,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1758,(R (R Z5562 u93 93) u117 117),Z1758,Z1758⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6256 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4306⟩,⟨⟨Z908,Z5283,Z908,Z908⟩,⟨Z2052,(R (R Z5648 u96 96) u117 117),Z2052,Z2052⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R (R Z6646 u35 35) u99 99) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4720 u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5398,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2386 126),Z5774,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3722,Z7044,Z3722,Z3722⟩⟩,⟨⟨Z440,(R (R Z4998 u100 100) u117 117),Z440,Z440⟩,⟨Z1424,(R Z5490 u117 117),Z1424,Z1424⟩,⟨(R Z2637 u35 35),Z5996,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨(R Z4105 u117 117),(R (R (R Z7690 u28 28) u35 35) u99 99),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5218 u117 117),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1879,(R (R Z5586 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6404,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4364⟩,⟨⟨(R u84 Z997 84),(R (R Z5309 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2097 57),(R Z5672 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3386,(R Z6754 u28 28),Z3386,Z3386⟩,(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4576 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5340 u96 96) u100 100),Z1046,Z1046⟩,⟨Z2171,(R (R Z5698 u100 100) u117 117),Z2171,Z2171⟩,⟨Z3517,(R (R Z6846 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z296,Z4944,Z296,Z296⟩,⟨(R u57 Z1253 57),(R Z5425 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2428,(R Z5807 u117 117),Z2428,Z2428⟩,⟨Z3806,(R (R Z7153 u35 35) u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u12 Z496 12),Z5024,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R Z5521 u93 93) u100 100),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6100,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4235,(R (R Z7798 u35 35) u99 99),Z4235,Z4235⟩⟩,⟨⟨(R u1 Z814 1),(R Z5247 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z5610 u96 96),Z1937,Z1937⟩,⟨(R u121 Z3060 121),Z6512,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1104,(R Z5357 u100 100),Z1104,Z1104⟩,⟨(R u108 Z2269 108),(R Z5724 u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3579,Z6889,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z335 7),(R Z4965 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1331,(R Z5444 u100 100),Z1331,Z1331⟩,⟨Z2507,(R Z5837 u127 127),Z2507,Z2507⟩,⟨Z3863,(R (R Z7258 u35 35) u99 99),Z3863,Z3863⟩⟩,⟨⟨Z615,(R Z5046 u127 127),Z615,Z615⟩,⟨Z1712,(R Z5543 u93 93),Z1712,Z1712⟩,⟨(R u120 Z2924 120),Z6184,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4282⟩,⟨⟨(R Z887 u20 20),Z5266,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5632 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z6584,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5378 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2321 u61 61),(R (R Z5749 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3663,(R Z6982 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z387,(R Z4985 u96 96),Z387,Z387⟩,⟨Z1372,(R Z5469 u117 117),Z1372,Z1372⟩,⟨(R u54 Z2579 54),(R Z5868 u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨(R Z4068 u93 93),(R (R Z7571 u35 35) u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z684,Z5203,Z684,Z684⟩,⟨(R Z1762 u100 100),(R Z5567 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4312 u127 127)⟩,⟨⟨Z932,(R Z5291 u127 127),Z932,Z932⟩,⟨Z2058,(R Z5654 u100 100),Z2058,Z2058⟩,⟨Z3326,Z6656,Z3326,Z3326⟩,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4922,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,Z5403,Z1184,Z1184⟩,⟨(R u126 Z2393 126),Z5781,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3739,Z7056,Z3739,Z3739⟩⟩,⟨⟨(R u12 Z456 12),Z5003,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1461,(R Z5498 u127 127),Z1461,Z1461⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6004 u35 35) u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z4116,(R Z7740 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R u7 Z722 7),(R Z5224 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R (R Z5590 u96 96) u100 100),Z1894,Z1894⟩,⟨Z3018,(R (R Z6422 u35 35) u99 99),Z3018,Z3018⟩,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R u84 Z1002 84),Z5316,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2119 121),(R (R Z5676 u100 100) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z6762 u116 116),Z3425,Z3425⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5344 u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2187,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2187,Z2187⟩,⟨Z3546,Z6851,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z317 7),(R Z4948 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5817,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3830,(R Z7161 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z535,Z5030,Z535,Z535⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5526 u93 93) u100 100),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2825,Z6118,Z2825,Z2825⟩,⟨Z4248,(R (R Z7824 u35 35) u99 99),Z4248,Z4248⟩⟩,⟨⟨(R u65 Z843 65),(R Z5252 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z5615 u96 96),Z1954,Z1954⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4650,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5362 u100 100) u127 127),Z1119,Z1119⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5730,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3594,Z6895,Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4969 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1339,(R (R Z5450 u100 100) u117 117),Z1339,Z1339⟩,⟨(R u57 Z2524 57),(R Z5842 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3875,(R (R Z7265 u35 35) u99 99),Z3875,Z3875⟩⟩,⟨⟨Z625,(R (R Z5053 u117 117) u127 127),Z625,Z625⟩,⟨Z1726,(R (R Z5550 u93 93) u127 127),Z1726,Z1726⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z6208 u35 35) u99 99),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4287⟩,⟨⟨Z897,Z5271,Z897,Z897⟩,⟨(R u71 Z2012 71),(R (R Z5637 u96 96) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6600,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z5384,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2344,Z5761,Z2344,Z2344⟩,⟨Z3707,(R Z6996 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4990 u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5477 u117 117),Z1384,Z1384⟩,⟨(R (R Z2608 u116 116) u118 118),Z5960,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4076 u100 100),(R (R (R Z7645 u28 28) u35 35) u99 99),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R Z700 u80 80),(R Z5209 u96 96),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1831,(R (R Z5573 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u121 Z2957 121),Z6352,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4320 u96 96)⟩,⟨⟨(R u84 Z945 84),(R Z5297 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2071,(R Z5661 u100 100),Z2071,Z2071⟩,⟨Z3341,(R (R Z6724 u35 35) u99 99),Z3341,Z3341⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z247,Z4926,Z247,Z247⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5408 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2402,Z5789,Z2402,Z2402⟩,⟨Z3756,(R Z7066 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z476,(R Z5008 u117 117),Z476,Z476⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2669,(R Z6022 u116 116),Z2669,Z2669⟩,⟨Z4196,(R (R (R Z7748 u28 28) u35 35) u99 99),Z4196,Z4196⟩⟩,⟨⟨(R u16 Z762 16),(R Z5230 u93 93),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1902,(R (R (R Z5594 u96 96) u100 100) u117 117),Z1902,Z1902⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4379 u93 93)⟩,⟨⟨(R u84 Z1010 84),Z5320,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2126 121),(R Z5681 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R (R Z6799 u35 35) u99 99),Z3446,Z3446⟩,(R Z4537 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4555,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5327 u93 93) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5689 u100 100) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3488,(R Z6827 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z287,Z4937,Z287,Z287⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5418 u93 93) u96 96),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2412,Z5797,Z2412,Z2412⟩,⟨Z3763,Z7140,Z3763,Z3763⟩⟩,⟨⟨(R Z487 u76 76),Z5015,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1553,(R (R Z5513 u93 93) u96 96),Z1553,Z1553⟩,⟨(R u54 Z2723 54),Z6056,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R Z4206 u100 100),(R (R Z7769 u35 35) u99 99),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R u16 Z773 16),(R Z5237 u96 96),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R Z1922 u117 117),(R Z5602 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),(R (R Z6468 u35 35) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4620 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5350 u96 96),Z1079,Z1079⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5713 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3569,(R (R Z6864 u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z325 71),(R Z4954 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5435 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u16 Z2463 16),(R Z5824 u117 117),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3841,Z7232,Z3841,Z3841⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5037,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u1 Z1668 1),(R Z5534 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2843,Z6138,Z2843,Z2843⟩,(R Z4264 u96 96)⟩,⟨⟨(R u65 Z853 65),Z5258,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u118 118),(R Z5623 u96 96),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3119 u116 116),(R (R Z6562 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R Z5369 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2308,Z5738,Z2308,Z2308⟩,⟨Z3614,(R (R Z6925 u35 35) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z344 7),(R Z4977 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),Z5458,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2548 121),(R Z5853 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3885,(R (R Z7277 u35 35) u99 99),Z3885,Z3885⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5196 u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1755,(R (R Z5558 u93 93) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2945 57),Z6244,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4297 u117 117)⟩,⟨⟨(R u84 Z904 84),Z5279,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2024 u99 99),(R (R Z5643 u96 96) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6636 u35 35) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4715 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1167 71),(R Z5393 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2380 126),(R Z5770 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3716,Z7037,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z428 65),(R Z4995 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5487 u127 127),Z1392,Z1392⟩,⟨Z2626,Z5984,Z2626,Z2626⟩,⟨Z4099,(R (R (R Z7671 u35 35) u99 99) u116 116),Z4099,Z4099⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5214,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1871,(R (R Z5580 u93 93) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6380,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4340⟩,⟨⟨Z958,(R Z5303 u117 117),Z958,Z958⟩,⟨(R u57 Z2086 57),(R (R Z5668 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z6743,Z3382,Z3382⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4567,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5334 u93 93),Z1025,Z1025⟩,⟨(R u108 Z2163 108),(R (R Z5694 u100 100) u117 117),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3501,(R (R (R Z6841 u28 28) u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z293,Z4941,Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z5422 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2420,(R Z5803 u117 117),Z2420,Z2420⟩,⟨Z3794,Z7147,Z3794,Z3794⟩⟩,⟨⟨Z491,(R Z5020 u127 127),Z491,Z491⟩,⟨Z1566,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1566,Z1566⟩,⟨(R Z2745 u61 61),Z6080,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4227,(R (R (R Z7780 u35 35) u99 99) u116 116),Z4227,Z4227⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z5241 u96 96),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1928,(R (R Z5607 u96 96) u127 127),Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z6492,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4631,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5354 u100 100),Z1088,Z1088⟩,⟨(R u108 Z2222 108),Z5720,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3575,(R Z6872 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z332 71),Z4960,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1317,(R (R Z5439 u96 96) u117 117),Z1317,Z1317⟩,⟨(R u108 Z2491 108),(R Z5831 u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3860,(R Z7254 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6164 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4275⟩,⟨⟨Z864,Z5262,Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z5628 u96 96) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),(R (R Z6574 u35 35) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5375,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5743 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R Z6949 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z366 71),(R Z4982 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),Z5466,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u54 Z2572 54),(R (R Z5859 u117 117) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z4059,(R Z7502 u28 28),Z4059,Z4059⟩⟩,⟨⟨(R u16 Z663 16),Z5200,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1759 u100 100),(R Z5564 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2949 121),Z6260,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4307⟩,⟨⟨Z910,Z5285,Z910,Z910⟩,⟨(R Z2053 u56 56),(R (R (R Z5649 u96 96) u117 117) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3317,(R (R (R Z6648 u35 35) u99 99) u116 116),Z3317,Z3317⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5399 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2388 126),(R Z5775 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3733,(R (R Z7046 u35 35) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z443 12),(R Z5000 u100 100),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1429 84),(R Z5493 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5998,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4107 u117 117),(R (R (R Z7716 u35 35) u99 99) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5221 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,(R (R Z5587 u96 96) u100 100),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6408,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u84 Z998 84),(R Z5312 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2112 121),(R Z5673 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3388,(R (R Z6757 u35 35) u99 99),Z3388,Z3388⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5341 u96 96),Z1047,Z1047⟩,⟨(R u108 Z2173 108),(R Z5700 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3519,(R Z6847 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z297,Z4945,Z297,Z297⟩,⟨(R u57 Z1254 57),(R Z5426 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2429,Z5809,Z2429,Z2429⟩,⟨Z3823,(R (R Z7155 u35 35) u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u12 Z499 12),(R Z5025 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R Z5522 u93 93) u100 100),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6108,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4236,(R (R (R Z7801 u35 35) u99 99) u116 116),Z4236,Z4236⟩⟩,⟨⟨(R u1 Z817 1),(R Z5248 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1946 u46 46),(R Z5611 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z3069 u127 127),Z6516,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4646 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5358 u100 100),Z1105,Z1105⟩,⟨(R u108 Z2271 108),Z5725,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4966 u93 93) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1336,(R Z5445 u100 100),Z1336,Z1336⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3864,Z7260,Z3864,Z3864⟩⟩,⟨⟨Z620,Z5049,Z620,Z620⟩,⟨Z1713,(R Z5544 u93 93),Z1713,Z1713⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6188,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4283⟩,⟨⟨(R u84 Z891 84),(R Z5267 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1993 7),(R Z5633 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4687,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,(R Z5752 u127 127),Z2332,Z2332⟩,⟨Z3668,(R Z6993 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z396 1),(R Z4986 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1373,(R Z5472 u127 127),Z1373,Z1373⟩,⟨(R Z2584 u58 58),(R (R Z5871 u117 117) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨(R Z4071 u96 96),Z7572,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨Z687,(R Z5204 u117 117),Z687,Z687⟩,⟨Z1763,(R (R Z5568 u93 93) u117 117),Z1763,Z1763⟩,⟨(R u121 Z2954 121),Z6276,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z938 u20 20),Z5292,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u120 Z2059 120),(R Z5657 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3333,Z6680,Z3333,Z3333⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4923 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R Z5404 u117 117),Z1196,Z1196⟩,⟨(R u126 Z2394 126),(R Z5782 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3741,Z7059,Z3741,Z3741⟩⟩,⟨⟨Z459,Z5004,Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6008,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R Z4119 u127 127),(R (R (R Z7741 u28 28) u35 35) u99 99),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5227 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,(R (R Z5591 u96 96) u100 100),Z1895,Z1895⟩,⟨(R u57 Z3019 57),(R (R Z6424 u35 35) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u84 Z1004 84),Z5317,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2121 121),(R Z5678 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3428,(R Z6769 u28 28),Z3428,Z3428⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4607 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5345 u96 96),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2189,(R (R Z5707 u100 100) u127 127),Z2189,Z2189⟩,⟨Z3547,Z6853,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z318 71),Z4950,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R (R Z5431 u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5818,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3833,(R Z7170 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5031,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u16 Z1614 16),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2836,Z6124,Z2836,Z2836⟩,⟨(R Z4251 u127 127),(R (R (R Z7825 u35 35) u99 99) u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5253 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R (R Z5616 u96 96) u127 127),Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6542 u28 28) u35 35) u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),Z5363,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5731 u127 127),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3595,Z6896,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z340 7),(R Z4971 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,(R Z5452 u100 100),Z1340,Z1340⟩,⟨(R u121 Z2535 121),Z5845,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3880,(R (R Z7272 u35 35) u99 99),Z3880,Z3880⟩⟩,⟨⟨Z632,(R Z5056 u127 127),Z632,Z632⟩,⟨Z1729,(R Z5551 u93 93),Z1729,Z1729⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6212,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4289⟩,⟨⟨Z899,Z5272,Z899,Z899⟩,⟨(R u71 Z2013 71),(R Z5638 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,(R (R Z6602 u35 35) u99 99),Z3231,Z3231⟩,(R (R Z4456 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),Z5385,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2345,Z5762,Z2345,Z2345⟩,⟨Z3708,Z7003,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z421 65),(R Z4991 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5480 u127 127),Z1388,Z1388⟩,⟨(R Z2611 u118 118),Z5964,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z4080,(R (R Z7653 u35 35) u99 99),Z4080,Z4080⟩⟩,⟨⟨(R Z701 u80 80),(R Z5210 u100 100),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1834,(R Z5575 u93 93),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6360,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u84 Z947 84),Z5298,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u120 Z2072 120),(R (R Z5662 u100 100) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z6732,Z3351,Z3351⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z267,Z4927,Z267,Z267⟩,⟨(R u84 Z1209 84),Z5410,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2404,Z5790,Z2404,Z2404⟩,⟨Z3758,(R Z7108 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R u126 Z1544 126),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2674,(R Z6024 u116 116),Z2674,Z2674⟩,⟨(R Z4199 u93 93),(R (R (R Z7749 u28 28) u35 35) u99 99),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R (R Z5231 u93 93) u117 117),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1908,(R (R Z5596 u96 96) u100 100),Z1908,Z1908⟩,⟨(R u57 Z3029 57),Z6448,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u84 Z1013 84),Z5321,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2128 121),(R Z5685 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R Z6808 u28 28),Z3447,Z3447⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4558,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5328 u93 93) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5691 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3491,(R (R Z6832 u35 35) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z289,(R Z4938 u93 93),Z289,Z289⟩,⟨(R u120 Z1224 120),(R (R Z5419 u93 93) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2413,(R Z5798 u117 117),Z2413,Z2413⟩,⟨Z3776,Z7142,Z3776,Z3776⟩⟩,⟨⟨(R Z488 u76 76),Z5016,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,(R (R Z5514 u93 93) u96 96),Z1554,Z1554⟩,⟨(R u54 Z2726 54),Z6060,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4212,(R Z7774 u116 116),Z4212,Z4212⟩⟩,⟨⟨(R u16 Z774 16),(R Z5238 u96 96),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1923 u117 117),(R Z5603 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4621,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u54 Z1080 54),(R (R Z5351 u96 96) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2214 u35 35) u44 44),Z5715,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3570,(R (R Z6866 u35 35) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z326 71),Z4955,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5436 u96 96),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5826,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3854,(R Z7248 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z548 12),(R Z5038 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1692 65),(R Z5535 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2848 u56 56),(R (R Z6144 u35 35) u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u65 Z854 65),Z5259,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),(R (R Z5624 u96 96) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4659 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5371,Z1129,Z1129⟩,⟨Z2310,(R Z5739 u117 117),Z2310,Z2310⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4978 u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5459,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2556 u117 117),Z5855,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3886,(R Z7341 u116 116),Z3886,Z3886⟩⟩,⟨⟨Z652,Z5197,Z652,Z652⟩,⟨Z1756,(R Z5559 u93 93),Z1756,Z1756⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u84 Z905 84),Z5280,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2030,(R Z5645 u96 96),Z2030,Z2030⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6642 u35 35) u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4716 u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1169 71),(R Z5396 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2382 126),Z5772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3718,Z7041,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z430 65),(R Z4996 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5488,Z1393,Z1393⟩,⟨(R Z2634 u35 35),Z5988,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z4100,(R (R Z7672 u35 35) u99 99),Z4100,Z4100⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5216,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1873,(R (R Z5582 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u121 Z2963 121),(R Z6394 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4352⟩,⟨⟨Z961,Z5305,Z961,Z961⟩,⟨(R u57 Z2089 57),(R Z5670 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z6745,Z3384,Z3384⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4571,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5336 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u108 Z2164 108),(R Z5696 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3503,(R Z6842 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z294,Z4942,Z294,Z294⟩,⟨(R u57 Z1242 57),(R Z5423 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,Z5805,Z2423,Z2423⟩,⟨Z3800,(R Z7150 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R Z492 u76 76),Z5021,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1568,(R (R Z5519 u93 93) u96 96),Z1568,Z1568⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6084,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4232,(R Z7785 u116 116),Z4232,Z4232⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5243 u96 96) u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1931,(R Z5608 u96 96),Z1931,Z1931⟩,⟨(R u121 Z3058 121),Z6500,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4635 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1089 54),(R Z5355 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z2225 108),(R Z5721 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3577,(R Z6881 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4961,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1322,(R Z5441 u96 96),Z1322,Z1322⟩,⟨(R u108 Z2497 108),(R Z5833 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3861,(R (R Z7255 u28 28) u116 116),Z3861,Z3861⟩⟩,⟨⟨Z606,(R Z5043 u117 117),Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2912 120),Z6168,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4276⟩,⟨⟨Z873,Z5263,Z873,Z873⟩,⟨(R u7 Z1986 7),(R Z5630 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R (R Z6576 u35 35) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4671 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5745,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3654,(R Z6972 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z367 71),(R Z4983 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨(R u54 Z2573 54),(R Z5862 u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z4060,(R Z7512 u28 28),Z4060,Z4060⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5201,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),(R (R Z5565 u93 93) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2950 121),Z6264,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4308⟩,⟨⟨Z915,(R Z5288 u117 117),Z915,Z915⟩,⟨(R Z2054 u56 56),(R (R Z5652 u96 96) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3318,(R (R Z6650 u35 35) u99 99),Z3318,Z3318⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,Z5401,Z1177,Z1177⟩,⟨(R u126 Z2390 126),Z5777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3735,Z7048,Z3735,Z3735⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5001 u100 100) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1435 84),Z5494,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2661 u116 116),Z6000,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4108 u117 117),(R Z7733 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5222 u93 93) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R (R Z5588 u96 96) u100 100),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u84 Z999 84),(R Z5313 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2115 121),(R Z5674 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z6759,Z3390,Z3390⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4587 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5342 u96 96),Z1049,Z1049⟩,⟨(R u108 Z2175 108),(R (R Z5701 u100 100) u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3521,(R (R Z6849 u35 35) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z298,Z4946,Z298,Z298⟩,⟨(R u121 Z1265 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2432,(R Z5810 u127 127),Z2432,Z2432⟩,⟨Z3824,(R (R (R Z7156 u35 35) u99 99) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u12 Z503 12),Z5027,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R Z5523 u93 93) u100 100),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6114,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4240 u117 117),(R (R (R Z7821 u35 35) u99 99) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5249 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z5612 u96 96),Z1951,Z1951⟩,⟨Z3071,Z6524,Z3071,Z3071⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4647 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5359 u100 100) u117 117),Z1108,Z1108⟩,⟨(R u108 Z2274 108),Z5726,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3591,Z6893,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4967 u93 93) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,(R Z5447 u100 100),Z1337,Z1337⟩,⟨(R u57 Z2512 57),(R Z5839 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7262,Z3866,Z3866⟩⟩,⟨⟨Z621,(R Z5050 u127 127),Z621,Z621⟩,⟨Z1723,(R Z5545 u93 93),Z1723,Z1723⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6192,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4284⟩,⟨⟨(R u84 Z892 84),Z5269,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1997 7),(R (R Z5634 u96 96) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),(R Z6594 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4688,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5381 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,Z5756,Z2336,Z2336⟩,⟨Z3672,(R (R (R Z6994 u28 28) u35 35) u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4987 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5475,Z1375,Z1375⟩,⟨Z2596,Z5956,Z2596,Z2596⟩,⟨(R Z4072 u96 96),(R (R Z7612 u35 35) u99 99),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨Z695,(R Z5207 u127 127),Z695,Z695⟩,⟨(R Z1764 u100 100),(R Z5570 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z940 u20 20),Z5293,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u120 Z2064 120),(R Z5658 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3337,Z6688,Z3337,Z3337⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4924 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),Z5406,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2396,(R Z5784 u117 117),Z2396,Z2396⟩,⟨Z3752,(R (R Z7061 u35 35) u99 99),Z3752,Z3752⟩⟩,⟨⟨Z472,Z5005,Z472,Z472⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2665 u99 99),Z6012,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4120 u127 127),(R Z7742 u28 28),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5228 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1898,(R (R Z5592 u96 96) u100 100),Z1898,Z1898⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u84 Z1007 84),Z5318,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2123 121),(R (R Z5679 u100 100) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,(R (R Z6772 u35 35) u99 99),Z3441,Z3441⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5346 u96 96),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2202,Z5710,Z2202,Z2202⟩,⟨Z3563,(R Z6854 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z319 71),(R Z4951 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5432 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5819 u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3835,Z7179,Z3835,Z3835⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5034,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5530 u93 93) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2839,Z6126,Z2839,Z2839⟩,⟨Z4256,(R (R (R Z7830 u35 35) u99 99) u116 116),Z4256,Z4256⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5254 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,(R Z5617 u96 96),Z1961,Z1961⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z6544 u28 28) u35 35) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4422 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),Z5365,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5734 u117 117),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3596,Z6920,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z341 7),(R Z4972 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R (R Z5453 u100 100) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2541 121),(R Z5846 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3881,(R (R Z7273 u35 35) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5193,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1743,(R Z5552 u93 93),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z6224,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4291⟩,⟨⟨(R u84 Z901 84),(R Z5273 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2018 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6604 u35 35) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨Z141,Z4703,Z141,Z141⟩,⟨(R u71 Z1161 71),(R Z5386 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2346,(R Z5767 u127 127),Z2346,Z2346⟩,⟨Z3710,(R Z7007 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z422 65),(R Z4992 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,⟨(R (R Z2612 u116 116) u118 118),Z5968,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4081,Z7654,Z4081,Z4081⟩⟩,⟨⟨(R Z702 u80 80),Z5211,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1837,(R (R Z5576 u93 93) u127 127),Z1837,Z1837⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4331⟩,⟨⟨(R u84 Z948 84),(R Z5299 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u120 Z2076 120),(R Z5665 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩,(R Z4489 u100 100)⟩⟩,⟨⟨⟨Z268,Z4929,Z268,Z268⟩,⟨(R u120 Z1212 120),(R Z5411 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2407,Z5791,Z2407,Z2407⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z484,(R Z5011 u127 127),Z484,Z484⟩,⟨(R u126 Z1545 126),(R (R Z5510 u93 93) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2680,Z6032,Z2680,Z2680⟩,⟨(R Z4200 u93 93),(R (R (R (R Z7752 u28 28) u35 35) u99 99) u116 116),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R (R Z5234 u93 93) u127 127),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1919,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1919,Z1919⟩,⟨(R u57 Z3030 57),Z6452,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4387 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z5322,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2136,(R (R Z5686 u100 100) u127 127),Z2136,Z2136⟩,⟨Z3454,(R (R Z6811 u35 35) u99 99),Z3454,Z3454⟩,Z4547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26640 ok26640)
