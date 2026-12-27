import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39799 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3285391) (lf 7453376395475658784780) (lf 286725)) (node (lf 810742502202318980) (lf 774711501595705384) (lf 1044943972181082182) (lf 810742502202318980)) (node (lf 6778560579) (lf 126456051843126) (lf 6778560579) (lf 6778560579)) (node (lf 1071984270166999206) (lf 765696606900404250) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1269899) (lf 864785690750451719) (lf 8191246163922941165590) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1035920280117870632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 8486466149786613104704) (lf 113263322349706) (lf 113263322349706)) (node (lf 1657386792661942320) (lf 1130514568956166192) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1269907) (lf 112159514902604) (lf 6494001601647080685604) (lf 1269907)) (node (lf 106114751783085) (lf 8855392013067104190508) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368581) (lf 1117009263874310228) (lf 14564368581) (lf 14564368581)) (node (lf 3227907) (lf 8559964864919107715080) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 7822194192156302082076) (lf 7305793452179133595690) (lf 121506840682637)) (node (lf 991285) (lf 98962758123572) (lf 991285) (lf 991285)) (node (lf 14832804045) (lf 137998776573974) (lf 14832804045) (lf 14832804045)) (node (lf 3227961) (lf 855758701360300040) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7231844335302459260950) (lf 1335435)) (node (lf 8486322021408760414342) (lf 7084369471799921393704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 12885426234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258153) (lf 1130500274231050272) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552868493) (lf 864790093830291508) (lf 6493992588950267789338) (lf 112711552868493)) (node (lf 11068316686594672459788) (lf 7896017206044386557996) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1062970472097415308) (lf 1035933474525855808) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007715) (lf 1130522266879852612) (lf 1007715) (lf 1007715))) (node (node (lf 116560313417874) (lf 1008923973335646294) (lf 8560081973902582349860) (lf 116560313417874)) (node (lf 8855234388183685070992) (lf 1116987273641754668) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881991) (lf 131955757547606) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 7231844327605877866504) (lf 3244303) (lf 3244303))) (node (node (lf 6509830173) (lf 98966515908636) (lf 7969849220534656024624) (lf 6509830173)) (node (lf 4094124085) (lf 136351522422836) (lf 4094124085) (lf 4094124085)) (node (lf 123160269340878) (lf 1130496974085505032) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 8560181037701221892104) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 85771235573788) (lf 747680006884605974) (lf 11074117765)) (node (lf 57727649128485) (lf 8486367057400671240232) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436399625) (lf 131948912263226) (lf 5436399625) (lf 5436399625)) (node (lf 61030076604459) (lf 1130531060825522212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 100064886997046) (lf 7231862355198526914592) (lf 647215)) (node (lf 3288719403) (lf 864785690750566444) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 963882476483821644) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 138004279394384) (lf 991349) (lf 991349))) (node (node (lf 2214780937) (lf 15033491552) (lf 7453277330577507614758) (lf 2214780937)) (node (lf 3557187621) (lf 954862082686664756) (lf 3557187621) (lf 3557187621)) (node (lf 729175) (lf 1117015860944076896) (lf 729175) (lf 729175)) (node (lf 3522845) (lf 8560027915313891016712) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 864776896402423836) (lf 7453367415764194721854) (lf 2886000675)) (node (lf 12886466742) (lf 8855301946572114755638) (lf 12886466742) (lf 12886466742)) (node (lf 7181492323) (lf 720652914447876108) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 8781695088973470040072) (lf 3424597) (lf 3424597)))) (node (node (node (lf 139273) (lf 1008898684568207400) (lf 7231979443291280621590) (lf 139273)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098593296392) (lf 1117024657037197370) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13503516619794991923246) (lf 1130507971483648042) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 112159514787898) (lf 7969849211738563002400) (lf 5435957261)) (node (lf 16040452267) (lf 8265006130714777223212) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 126457528238156) (lf 6107619411) (lf 6107619411)) (node (lf 16712106200) (lf 7305541231908302716936) (lf 16712106200) (lf 16712106200))) (node (node (lf 85231410240267290920763402) (lf 16644137080) (lf 909818389563260966) (lf 85231410240267290920763402)) (node (lf 104465887019158) (lf 7822338320538517733428) (lf 104465887019158) (lf 104465887019158)) (node (lf 1117015867454570708) (lf 136347495776356) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260715) (lf 7453250292487068925960) (lf 3260715) (lf 3260715))) (node (node (lf 55528357437477) (lf 10469802012) (lf 1071961172301447230) (lf 55528357437477)) (node (lf 12953452704) (lf 963870381855916086) (lf 12953452704) (lf 12953452704)) (node (lf 65428391780423) (lf 1130493676490096662) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490145) (lf 7969732107153134878732) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 7969903243938975268876) (lf 548883)) (node (lf 88859811084653856798556166) (lf 94569274638376) (lf 1071967769371213898) (lf 88859811084653856798556166)) (node (lf 6778560517) (lf 131953610063926) (lf 6778560517) (lf 6778560517)) (node (lf 1908841) (lf 1130511268944838682) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582149) (lf 94564040146951) (lf 999881586957221910) (lf 24740152582149)) (node (lf 95668988559498) (lf 11275108392) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 1008911876090445888) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074417) (lf 1130531061630828592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 112159515033676) (lf 8191102056431446442020) (lf 12013723795)) (node (lf 106114751766697) (lf 9150548925446248644652) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106488855) (lf 1117009263874359380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 6493947543058389352456) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 8855211860285916020764) (lf 7453376411968333201450) (lf 2214846487)) (node (lf 991273) (lf 1008905279289163828) (lf 991273) (lf 991273)) (node (lf 1826911) (lf 138000521404464) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 8781505937789120135176) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3416479) (lf 8191075027137100775446) (lf 1597603)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 1035940071326974010) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 137999447359520) (lf 8121032745) (lf 8121032745))) (node (node (lf 6346382602072256233604) (lf 98965375451188) (lf 7453277323980437848090) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1080969471202246720) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 138001997496390) (lf 679987) (lf 679987))) (node (node (lf 3691175955) (lf 1117010364392734806) (lf 882795692287361060) (lf 3691175955)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 131948912345178) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 7969714090555602108424) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 9150404801462079504412) (lf 7453376415266868084784) (lf 87046201075363972919820304)) (node (lf 4362575917) (lf 963870381587251254) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 1130511267736879112) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490121) (lf 8191264170624869285896) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 6494019608349008805910) (lf 13221798021)) (node (lf 3288670217) (lf 105564391079976) (lf 3288670217) (lf 3288670217)) (node (lf 5973352517) (lf 123152416636986) (lf 5973352517) (lf 5973352517)) (node (lf 13355992207350703931434) (lf 1130507971215212582) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1433745) (lf 100064887078966) (lf 7453232291282698944544) (lf 1433745)) (node (lf 3154468903) (lf 94564040261676) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 13690945612) (lf 7583965263) (lf 7583965263)) (node (lf 2040053) (lf 1130531064315183192) (lf 2040053) (lf 2040053))) (node (node (lf 729111) (lf 136348770959460) (lf 7231979452087373643814) (lf 729111)) (node (lf 134152566751396) (lf 98963160514612) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288981) (lf 9150621011627589025888) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 7010510420318724866056) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 9150449837458353291292) (lf 8560172060188781084734) (lf 11476967587)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 1130496974353940492) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424599) (lf 7010438364923710062604) (lf 3424599) (lf 3424599)))) (node (node (node (lf 756683911430455428) (lf 92368305733672) (lf 7969849206241004863510) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 9150548923247225389096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 58829979623499) (lf 8265060184905422045248) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 1103492970789290026) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288604689) (lf 123154631229498) (lf 7305793446681575456800) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 8855301941074556616748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 136353133035596) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 8190984947447971807240) (lf 1007707) (lf 1007707))) (node (node (lf 10470252682) (lf 756690503197851676) (lf 1044926379995037734) (lf 10470252682)) (node (lf 4362526773) (lf 112162266251316) (lf 4362526773) (lf 4362526773)) (node (lf 136354476007638) (lf 16643981412) (lf 136354476007638) (lf 136354476007638)) (node (lf 3522861) (lf 8781415865796572561416) (lf 3522861) (lf 3522861))) (node (node (lf 88255274414891845003001860) (lf 10469851164) (lf 8781695118660283990078) (lf 88255274414891845003001860)) (node (lf 5033746499) (lf 1035927976699183158) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 1130507970141470742) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424613) (lf 7231889365801174908940) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 8560262104693537964044) (lf 1138821)) (node (lf 127004935774371) (lf 7896017203845363302440) (lf 1071975465952673872) (lf 127004935774371)) (node (lf 117111747289221) (lf 963875879145439290) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 137999044706330) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143932933) (lf 94567328989228) (lf 8560262110191096102934) (lf 42333143932933)) (node (lf 26941055131661) (lf 1116985074618548264) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1008911876761583680) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 1130514569895690302) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295474323) (lf 1008922873824018516) (lf 765702101975515172) (lf 14295474323)) (node (lf 132504104607917) (lf 1116987273641672748) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 136353669906516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 693629114774667272) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 7084360458003596869660) (lf 7969903260431649685546) (lf 4228112411)) (node (lf 34638576115739) (lf 1116991671688265780) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 138003608412254) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 7969876220142187741192) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7010501420816051503126) (lf 2483101701)) (node (lf 3288670247) (lf 1080956277062320168) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865442438) (lf 116554944118842) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803241) (lf 1130494776941264932) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980775231620) (lf 12080734260) (lf 8191237158922709663770) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 131954281152576) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1130534361642156102) (lf 2007219) (lf 2007219))) (node (node (lf 5838921751) (lf 7114276871) (lf 8781541981979301953572) (lf 5838921751)) (node (lf 3959840803) (lf 11543593004) (lf 3959840803) (lf 3959840803)) (node (lf 999917328870719638) (lf 1117019159478976602) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244315) (lf 6272631650169745866760) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454609) (lf 954848888547131420) (lf 7969903263730184568880) (lf 123708011454609)) (node (lf 4094009373) (lf 1035927976698921014) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179297) (lf 137997836746760) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391821) (lf 999873890375827464) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 810740300963545128) (lf 765694405394120726) (lf 319495)) (node (lf 97318121824421) (lf 918826689671823400) (lf 97318121824421) (lf 97318121824421)) (node (lf 5973254153) (lf 136347495727162) (lf 5973254153) (lf 5973254153)) (node (lf 131957301805228) (lf 91267317497894) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1433735) (lf 100064887128118) (lf 7010555469509138186272) (lf 1433735)) (node (lf 7449468967) (lf 94565114003500) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 1035940071327170636) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1071984262515638376) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056276323024904) (lf 15436177510) (lf 8191210143922015158310) (lf 1261056276323024904)) (node (lf 3691307031) (lf 7822284277342989189172) (lf 3691307031) (lf 3691307031)) (node (lf 8120967257) (lf 15033253984) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 747672310303211528) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 9150503880653881835548) (lf 8560181067388035842110) (lf 12013854883)) (node (lf 4362592289) (lf 918834386655871030) (lf 4362592289) (lf 4362592289)) (node (lf 13134604253569890156580) (lf 1130514566540247052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440987) (lf 8191029985643268849676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 92368641532038) (lf 11274616839) (lf 7305793441184017317910) (lf 92368641532038)) (node (lf 1400875) (lf 92366091010088) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7896161332227578953792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1130522265135022122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 136348770959418) (lf 891800692518862880) (lf 10805715085)) (node (lf 62125695672337) (lf 8265060173910305767468) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623812) (lf 117661971955796) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056429) (lf 6124994647185017716744) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 8264898035527627112476) (lf 7453277332776530870314) (lf 18143888236557)) (node (lf 8120705079) (lf 8486457135990288580660) (lf 8120705079) (lf 8120705079)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 792708306576998408) (lf 3309873) (lf 3309873))) (node (node (lf 99517413531813) (lf 6715389554328785485864) (lf 8560199085085080240196) (lf 99517413531813)) (node (lf 15235326147) (lf 8855446061760190873654) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 82471224475670) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359079) (lf 7453277316283856453644) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 7453178242589612261398) (lf 1204359)) (node (lf 127005875298467) (lf 8486313014205142695976) (lf 8781695132953935151192) (lf 127005875298467)) (node (lf 116561454579844) (lf 1035933474257109050) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642341) (lf 1130534358689366042) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 6272613645666841002010) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 136350717116456) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 105560230625344) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007735) (lf 1130531062570352702) (lf 1007735) (lf 1007735))) (node (node (lf 14295670941) (lf 1080980467862077524) (lf 7453277329477995986980) (lf 14295670941)) (node (lf 132503030800529) (lf 8855446056262632734764) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215052822) (lf 1117010363385938006) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260685) (lf 8781343808202534502408) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 810733701544968220) (lf 1044928579018293290) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 1116991671688314932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 1130488177992351752) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162439) (lf 7453376393276635529224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 9328607239) (lf 7010510428015306260502) (lf 1122437)) (node (lf 7046766631) (lf 7896071247040891846696) (lf 7046766631) (lf 7046766631)) (node (lf 7047012421) (lf 117653784674362) (lf 7047012421) (lf 7047012421)) (node (lf 1117024664621465768) (lf 1130512369127571492) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 253959) (lf 918834388870463542) (lf 7969903251635556663322) (lf 253959)) (node (lf 1062946280693907596) (lf 819749696892747820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 954875278302806092) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 1130531063375659082) (lf 1859795) (lf 1859795))) (node (node (lf 117657878806662) (lf 1138778) (lf 6494019617145101828134) (lf 117657878806662)) (node (lf 12148170899) (lf 819754095341912116) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 868442) (lf 5973401685) (lf 5973401685)) (node (lf 3375389) (lf 7453223270889304653832) (lf 3375389) (lf 3375389))) (node (node (lf 123158188531856) (lf 1080949679992553500) (lf 8560262124484747264048) (lf 123158188531856)) (node (lf 11732417495893935505438) (lf 7822284278442500816950) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709823844512) (lf 1130534357481406472) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244369) (lf 8560262102494514708488) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 954855489039663144) (lf 7453277321781414592534) (lf 1368199)) (node (lf 128104984289447) (lf 112161460944936) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094281) (lf 1117019159478976570) (lf 7047094281) (lf 7047094281)) (node (lf 61030076833871) (lf 1130531060959739942) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 7231979448788838760480) (lf 1187857)) (node (lf 12819243183) (lf 7527136367765052981292) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 13691027532) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 1117024658043895920) (lf 7969876236634862157862) (lf 50029725442067)) (node (lf 105015642841255) (lf 864790091213045812) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509781) (lf 1080990361923141732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309863) (lf 6494019600652427411464) (lf 3309863) (lf 3309863))) (node (node (lf 8338730055520019054755) (lf 1116978477548650524) (lf 8191264200311683235902) (lf 8338730055520019054755)) (node (lf 106115624206496) (lf 7896161326730020814902) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616103) (lf 1130531059214909452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 7453178237092054122508) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 810742500255236140) (lf 8191237156723686408214) (lf 221195)) (node (lf 58827831861283) (lf 1008898682219397160) (lf 58827831861283) (lf 58827831861283)) (node (lf 927853687049044106) (lf 8855392024062220468288) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 1130507971886301232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 12886007872) (lf 1044923081460154400) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 8265096202707324796972) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564368595) (lf 9150593983432754987092) (lf 14564368595) (lf 14564368595)) (node (lf 137455329968348) (lf 7453160220494521352200) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10805813403) (lf 92369446043676) (lf 7453340383171314171946) (lf 10805813403)) (node (lf 532533) (lf 963869282344288308) (lf 532533) (lf 532533)) (node (lf 12765696388194831515674) (lf 16107044970) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3473717) (lf 8781442887394336833544) (lf 3473717) (lf 3473717))) (node (node (lf 810742502202319010) (lf 7822194198753371848744) (lf 8781623064364780814404) (lf 810742502202319010)) (node (lf 14161633475) (lf 1116992771199893558) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 1130534358420930582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 7453340366678639755276) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 8191246158425383026700) (lf 548869)) (node (lf 1368103) (lf 8486276985408123666472) (lf 8560262136579375169606) (lf 1368103)) (node (lf 5704884293) (lf 1080963973644107830) (lf 5704884293) (lf 5704884293)) (node (lf 1044962122311188646) (lf 1130496975293464602) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1400971) (lf 918828891312324652) (lf 8560181045397803286550) (lf 1400971)) (node (lf 783720904639398026) (lf 92366091092008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 963875880487796800) (lf 1679437) (lf 1679437)) (node (lf 1657386792259289136) (lf 138000521101360) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1466515) (lf 1008918476045942860) (lf 7453232293481722200100) (lf 1466515)) (node (lf 106114751783081) (lf 9150539918246993887276) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804037) (lf 14227898452) (lf 14832804037) (lf 14832804037)) (node (lf 3252619) (lf 8781325793804024987656) (lf 3252619) (lf 3252619))) (node (node (lf 14832345229) (lf 774704903854850076) (lf 7453367404769078444074) (lf 14832345229)) (node (lf 532521) (lf 98963160776756) (lf 532521) (lf 532521)) (node (lf 14832803997) (lf 137999045009434) (lf 14832803997) (lf 14832803997)) (node (lf 3277113) (lf 7969849198544423469064) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7453205264187376533526) (lf 1597579)) (node (lf 8486322024707362447494) (lf 7527091329569755938856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118211393151171) (lf 954875276826345530) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121098345) (lf 1130507970812559392) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479093893) (lf 954862086377865268) (lf 7453232287984164061210) (lf 112710479093893)) (node (lf 97318390292645) (lf 810742496966901804) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8855473088855513284672) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 1130525565414785092) (lf 1007699) (lf 1007699))) (node (node (lf 116560313335940) (lf 1008923973604081750) (lf 7231979450987862016036) (lf 116560313335940)) (node (lf 8855301943827497320592) (lf 11543543852) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881943) (lf 136353804124246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260687) (lf 7305631303900850290696) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 819740897981153308) (lf 7305793455477668479024) (lf 53330676293661)) (node (lf 4094124077) (lf 864791188308705334) (lf 4094124077) (lf 4094124077)) (node (lf 14967029966) (lf 1130500272620437512) (lf 14967029966) (lf 14967029966)) (node (lf 3342663) (lf 8781541966586139164680) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 864776894657298439) (lf 7969741119849947774998) (lf 13221601413)) (node (lf 2751766537) (lf 864783494545932328) (lf 2751766537) (lf 2751766537)) (node (lf 7047159879) (lf 136347495645242) (lf 7047159879) (lf 7047159879)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 7305649331493499338784) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 918828887084318764) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8265105227498765598796) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 138004682096720) (lf 958565) (lf 958565))) (node (node (lf 270359) (lf 15033524320) (lf 7969786164642314584102) (lf 270359)) (node (lf 4094074917) (lf 963869282075623476) (lf 4094074917) (lf 4094074917)) (node (lf 8120901719) (lf 15033204832) (lf 8120901719) (lf 8120901719)) (node (lf 3178785) (lf 8781388844198808289288) (lf 3178785) (lf 3178785))) (node (node (lf 3422871587) (lf 864776897073512476) (lf 882809985938522174) (lf 3422871587)) (node (lf 12886466734) (lf 9150449851752004452406) (lf 12886466734) (lf 12886466734)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 6051207673089068548108) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2751602697) (lf 92368037249064) (lf 7305766419586253045782) (lf 2751602697)) (node (lf 128104984289417) (lf 963862685274521640) (lf 128104984289417) (lf 128104984289417)) (node (lf 12101532535098593280008) (lf 16107044922) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 132507192058063) (lf 1130511270018580522) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 6040272903) (lf 8191210140623480274976) (lf 2214731785)) (node (lf 12819226791) (lf 864785693166534700) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1117004865827848268) (lf 14430150867) (lf 14430150867)) (node (lf 136905574121688) (lf 7453115184498247565320) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 85232590831888008332066826) (lf 6346436651858344083484) (lf 7969903258232626429990) (lf 85232590831888008332066826)) (node (lf 100617260679318) (lf 918833286741590068) (lf 100617260679318) (lf 100617260679318)) (node (lf 123159866687700) (lf 868452) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309867) (lf 765686708812726280) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 9150620974244193681436) (lf 8191327250706466537534) (lf 55528894308389)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 1130494776001740822) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 8191264172823892541452) (lf 548899)) (node (lf 88859811120685952419553286) (lf 810740295796162600) (lf 8781650089261079969866) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 136351656640566) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 1130512368456482842) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 24740957921293) (lf 94567060422700) (lf 1044917583902015510) (lf 24740957921293)) (node (lf 1417261) (lf 9150620980841263448104) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 105559827890240) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057856689) (lf 1130534360165761072) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 1080976070084001868) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 97318390276241) (lf 117659287601196) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641470535) (lf 14227947604) (lf 52232641470535) (lf 52232641470535)) (node (lf 3416479) (lf 7010456377123196321800) (lf 3416479) (lf 3416479))) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 891806190077001770) (lf 4228128799)) (node (lf 11511308769138041061416) (lf 9150593965840568942644) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 53332690034775) (lf 138001460928574) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 7305793433487435923464) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8560009908611962896406) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 918826688061063208) (lf 2751782949) (lf 2751782949)) (node (lf 963883583311200390) (lf 1080976068271767610) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803303) (lf 1130525562998865952) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7526974222789667537028) (lf 1116991672695062580) (lf 7231979445490303877146) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 810742498040643628) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 1116998268758081600) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1130522267014070342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659603) (lf 1117010364661170262) (lf 7969876235535350530084) (lf 5838659603)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962176198) (lf 819290) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277079) (lf 8191075019440519381000) (lf 3277079) (lf 3277079))) (node (node (lf 106113677893777) (lf 100066027552796) (lf 891809488611885104) (lf 106113677893777)) (node (lf 4362575901) (lf 100061598400566) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315872) (lf 1130512367248523272) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195211) (lf 8560199052099731406856) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 7010528442413815775254) (lf 1105927)) (node (lf 7046832169) (lf 7822338313941447966760) (lf 7046832169) (lf 7046832169)) (node (lf 7047094341) (lf 1080987063388209210) (lf 7047094341) (lf 7047094341)) (node (lf 16175177933) (lf 1130511269750145062) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 8560036935707285307424) (lf 1695889)) (node (lf 4228243499) (lf 1008900880973905964) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 1008918473428697164) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007253) (lf 1130534362850115672) (lf 2007253) (lf 2007253))) (node (node (lf 270345) (lf 1138788) (lf 7305766428382346068006) (lf 270345)) (node (lf 1499191) (lf 1116991671687921716) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 126458870415456) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 7231871349203642138632) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 105563585773596) (lf 8781532989073698357310) (lf 12013838499)) (node (lf 4362592317) (lf 918834385582129206) (lf 4362592317) (lf 4362592317)) (node (lf 13134604255219359170628) (lf 1130500272888872972) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490135) (lf 7231799293808627335180) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 1080956278874701864) (lf 8191210135125922136086) (lf 79174032212100)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 58829979639883) (lf 918839884214009920) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 909820591472197674) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 9328951354) (lf 882793493264105504) (lf 5436088337)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 5682272789415183171592) (lf 1007675) (lf 1007675))) (node (node (lf 85772310036618) (lf 7084306414808068325404) (lf 8560262118987189125158) (lf 85772310036618)) (node (lf 450613) (lf 954862083089530932) (lf 450613) (lf 450613)) (node (lf 136354476007636) (lf 1080990361923174502) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178801) (lf 7231916385199915925512) (lf 3178801) (lf 3178801))) (node (node (lf 95119098552483) (lf 131951865233436) (lf 891820483728162884) (lf 95119098552483)) (node (lf 13356277955) (lf 100062672404534) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 1130511268676403222) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 7453250294686092181516) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 5903651740395191353366) (lf 1204357)) (node (lf 100617059377319) (lf 810740297943646248) (lf 1071978764487606352) (lf 100617059377319)) (node (lf 116561924366530) (lf 105559156588602) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584161895) (lf 1130522264061280282) (lf 7584161895) (lf 7584161895))) (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 8560289131788860375062) (lf 42334217805837)) (node (lf 33538124898341) (lf 11275157544) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871693) (lf 9150593972437638709312) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124957360) (lf 138001460625470) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14295670931) (lf 1008922874092453972) (lf 7969759141945038684196) (lf 14295670931)) (node (lf 132503030833297) (lf 11543461932) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907479) (lf 1117010363385856086) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 7969687068957837836296) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 7527082315773431414812) (lf 8191264189316566958122) (lf 6375596059)) (node (lf 34638576050203) (lf 12080414772) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1130480481410842632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7453223278585886048278) (lf 2483134469)) (node (lf 26940786663433) (lf 1116985074618155048) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 116555346772026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880550) (lf 1130496975964553252) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 253969) (lf 100059450884103) (lf 7453376403172240179226) (lf 253969)) (node (lf 130303739076749) (lf 819749694074175532) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 136352327729216) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 138002265931850) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 9329000538) (lf 1071946878650286116) (lf 84023517546408279781031942)) (node (lf 3959840787) (lf 9150666019036560490540) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 15435874394) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 6493992579054663139336) (lf 3277083) (lf 3277083))) (node (node (lf 105563922071696) (lf 85767947239452) (lf 8191264192615101841456) (lf 105563922071696)) (node (lf 1564735) (lf 100062672142390) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1130522262853320712) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457357) (lf 1044909887320621064) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 810740301231980584) (lf 7969759134248457289750) (lf 581639)) (node (lf 92919941079177) (lf 918826690074476584) (lf 92919941079177) (lf 92919941079177)) (node (lf 7046995977) (lf 819258) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 137999850012710) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1080963975187660854) (lf 7453277327278972731424) (lf 1695879)) (node (lf 7449600047) (lf 1080958476085575724) (lf 7449600047) (lf 7449600047)) (node (lf 7584096337) (lf 112157300392012) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 1130534363923857512) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 131948912394247) (lf 8781505954281794551846) (lf 1269787)) (node (lf 34638307680295) (lf 7896071253637961613364) (lf 34638307680295) (lf 34638307680295)) (node (lf 794713) (lf 9150666047623862812768) (lf 794713) (lf 794713)) (node (lf 3211559) (lf 7969741112153366380552) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 116558702215196) (lf 8781541996272953114686) (lf 15235080355)) (node (lf 35738356162593) (lf 8855355989767643299894) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604255219358924836) (lf 137998105182220) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3473755) (lf 6051225687487578062860) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92368641532036) (lf 11275395112) (lf 7453367393773962166294) (lf 92368641532036)) (node (lf 58827026571307) (lf 1080956277062582312) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 8265096213702441074752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974385) (lf 1130525563669954602) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 1138746) (lf 8560181050895361425440) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 9150503889449974857772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531287650886656082) (lf 116555346821204) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056413) (lf 7010438362724686807048) (lf 2056413) (lf 2056413))) (node (node (lf 1279055281669775386) (lf 756690506016423964) (lf 7969786166841337839658) (lf 1279055281669775386)) (node (lf 450601) (lf 8855392017465150701620) (lf 450601) (lf 450601)) (node (lf 50033349713947) (lf 131956831289446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 7969786148149640167432) (lf 3326257) (lf 3326257))) (node (node (lf 95119098552453) (lf 774711498777133096) (lf 972885277557784644) (lf 95119098552453)) (node (lf 13624729795) (lf 123157516910646) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 137998776270870) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408231) (lf 7969786150348663422988) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 8191048005539336503318) (lf 1335431)) (node (lf 127005875364007) (lf 8855247895680004816936) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561924366468) (lf 105560230330426) (lf 116561924366468) (lf 116561924366468)) (node (lf 7584161893) (lf 1130493677161185312) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000834017453136398098442) (lf 819754097288069172) (lf 7010483408616565243930) (lf 81000834017453136398098442)) (node (lf 11068316686594672508964) (lf 7084360466799689891884) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1062962225558880396) (lf 1080969471202197568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947))) (node (node (lf 14295670917) (lf 1117009265149542484) (lf 792723699739787300) (lf 14295670917)) (node (lf 132504104607889) (lf 9150593961442522431532) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110882003) (lf 14362116182) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293453) (lf 6051252706886319079432) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 810733701947621404) (lf 8781650071668893925418) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 12080463924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160269340878) (lf 1130491476527284232) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211591) (lf 891787498379329544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 774704907143184412) (lf 7231871356900223533078) (lf 11074084997)) (node (lf 57727112241161) (lf 864783493472190504) (lf 57727112241161) (lf 57727112241161)) (node (lf 4765294601) (lf 14362001466) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880488) (lf 1130514568150859812) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 647175) (lf 954863185621057590) (lf 8191264180520473935898) (lf 647175)) (node (lf 1062944631225090188) (lf 819749697295401004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 8855392030659290234956) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 123154362826848) (lf 7010528451209908797478) (lf 963870385950048390)) (node (lf 12282388643) (lf 9150404814656219037748) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 16107044954) (lf 6510288983) (lf 6510288983)) (node (lf 3391773) (lf 738665111048454152) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 1116978477548388380) (lf 8781623053369664536624) (lf 1335331)) (node (lf 11732417495893667069982) (lf 7896071254737473241142) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 8781623031379431981064) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 954855489308098600) (lf 7969786155846221561878) (lf 1630343)) (node (lf 128104447402121) (lf 8265096200508301541416) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159817) (lf 15435874362) (lf 7047159817) (lf 7047159817)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 12214919222) (lf 7305766425083811184672) (lf 1140957193)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1035940071595622476) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1117024658312331376) (lf 7453376409769309945894) (lf 50031738724379)) (node (lf 105015642841239) (lf 8486367063997741006900) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043093) (lf 1117019159478976612) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162411) (lf 7010528434717234380808) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 10469720092) (lf 8560199081786545356862) (lf 1351717)) (node (lf 12953567408) (lf 8855392018564662329398) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7453205258689818394636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 819749699241558060) (lf 8560172038198548529174) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8486511172588747358248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 9150539929242110165056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 1130511270421233712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 12886040640) (lf 8560262115688654241824) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 954857685714108460) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832804051) (lf 123159530176596) (lf 14832804051) (lf 14832804051)) (node (lf 3187075) (lf 675614716265152520) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 6641602571436743295004) (lf 7969849217236121141290) (lf 88521223397517)) (node (lf 8120705077) (lf 963869283015376948) (lf 8120705077) (lf 8120705077)) (node (lf 15101305045) (lf 16643981418) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 7231979435594699227144) (lf 3522869) (lf 3522869))) (node (node (lf 774711505958748292) (lf 7895981175048344272936) (lf 8781695121958818873412) (lf 774711505958748292)) (node (lf 15235375299) (lf 12214632502) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1130491477735243802) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 8781505939988143390732) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286727) (lf 3375473) (lf 8781541968785162420236) (lf 286727)) (node (lf 56628540153895) (lf 8855211866882985787432) (lf 8781695123058330501190) (lf 56628540153895)) (node (lf 6778626117) (lf 1116992771199942710) (lf 6778626117) (lf 6778626117)) (node (lf 1071984270166769830) (lf 1130500273828397082) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1663115) (lf 954857688331354156) (lf 909809593470238742) (lf 1663115)) (node (lf 95669055742090) (lf 1080956277062664232) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921925) (lf 9150548936441364922432) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107241) (lf 1130522265537675312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1728659) (lf 112159246549068) (lf 747687703466000420) (lf 1728659)) (node (lf 132503030849705) (lf 116559775957036) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002018649834406084) (lf 1035944469642133588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 5903651732698609958920) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 774704904525938716) (lf 882798990822244394) (lf 990879889489084556)) (node (lf 8120705065) (lf 1116991671688183860) (lf 8120705065) (lf 8120705065)) (node (lf 14832738461) (lf 137999850315814) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 8191210127429340741640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3375485) (lf 720658409120333846) (lf 1335443)) (node (lf 8486322024707295297670) (lf 819747497869492264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 112156226453562) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 1130512368859136032) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835717) (lf 963869285364187188) (lf 8191102050933888303130) (lf 112711552835717)) (node (lf 97318390292621) (lf 8264952087519248678956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1130534361507938372) (lf 811091) (lf 811091))) (node (node (lf 116560313417860) (lf 1035945571099918422) (lf 8781505953182282924068) (lf 116560313417860)) (node (lf 8855301943827497287824) (lf 1035922479409578028) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441649815) (lf 123152416637018) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 7453205256490795139080) (lf 3293455) (lf 3293455))) (node (node (lf 6509830161) (lf 7084369465202851627036) (lf 882802289357127728) (lf 6509830161)) (node (lf 4094124061) (lf 918834384642457654) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1130507969201946632) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 909801896888844296) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1351813) (lf 963856091493089308) (lf 8191102048734865047574) (lf 1351813)) (node (lf 7046766629) (lf 8855301938875533361192) (lf 7046766629) (lf 7046766629)) (node (lf 5973270537) (lf 737338) (lf 5973270537) (lf 5973270537)) (node (lf 13355992209000575549514) (lf 1130496976098770982) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 738678305187987488) (lf 1187979)) (node (lf 4228259887) (lf 954857684640153644) (lf 4228259887) (lf 4228259887)) (node (lf 1071978770998051014) (lf 9150548943038434689100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958549) (lf 1130525566756962392) (lf 958549) (lf 958549))) (node (node (lf 188425) (lf 126452897726564) (lf 8560081975002093977638) (lf 188425)) (node (lf 11363716799950764785700) (lf 98962086772788) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510288981) (lf 1035951066711900256) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 6272640657369000624136) (lf 3277089) (lf 3277089))) (node (node (lf 6644097059) (lf 864776897476165660) (lf 7969876249829001691198) (lf 6644097059)) (node (lf 105565935550638) (lf 105565330604086) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 6272568601973985820684) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335881) (lf 92368305684520) (lf 7453340372176197894166) (lf 335881)) (node (lf 792726454291169416) (lf 8265105207707556298792) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 16643981370) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1130512369530224682) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473609) (lf 9328869434) (lf 8560145022098342395936) (lf 3288473609)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 13691076684) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 630578719991365640) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897477251082) (lf 6641584557038233780252) (lf 8560199068592405823526) (lf 85232590957989897477251082)) (node (lf 104465886920854) (lf 8486421107193269551156) (lf 104465886920854) (lf 104465886920854)) (node (lf 1117015867454570708) (lf 1117024657037197412) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375405) (lf 7969759126551875895304) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 126454307012636) (lf 8560262132181328658494) (lf 55528894341157)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 1130496975025029142) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 7231871351402665394188) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 8781559983183671934988) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7084360464600666636328) (lf 999917870841004112) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 918839882200645690) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755045) (lf 1103492969715548186) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143965709) (lf 94567328858156) (lf 1071939182068891670) (lf 42333143965709)) (node (lf 26941055131685) (lf 126455112319016) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 105560230543424) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507124990184) (lf 1130511271360757822) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013756563) (lf 1117004867103031372) (lf 8781397866791225835556) (lf 12013756563)) (node (lf 132503030833321) (lf 1008900880974168108) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641470487) (lf 9150666041026793046100) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 7305604282303086018568) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 94568469331996) (lf 8781541985277836836906) (lf 6375612447)) (node (lf 34638710399003) (lf 123157382692916) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 138001997799494) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244351) (lf 7453367386077380771848) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3473789) (lf 6272631657866327261206) (lf 1089541)) (node (lf 22542605918217) (lf 92365017006120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 1117004865827602490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404841) (lf 1130531060557086752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7527046280383705464964) (lf 1116991672963498036) (lf 7453340374375221149722) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 12885770304) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 3691241495) (lf 14362402902) (lf 891802891542118436) (lf 3691241495)) (node (lf 3959857203) (lf 1080958476085968940) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176150) (lf 126450951569498) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3490073) (lf 8560009900915381501960) (lf 3490073) (lf 3490073))) (node (node (lf 123705863938193) (lf 864776894657544220) (lf 8781541988576371720240) (lf 123705863938193)) (node (lf 4094074925) (lf 1008906378532044854) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 1103492968507588616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293515) (lf 8781559980984648679432) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 10470121500) (lf 7231889371298733047830) (lf 73735)) (node (lf 57727649128457) (lf 918826689000734760) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436383241) (lf 1117015860944044090) (lf 5436383241) (lf 5436383241)) (node (lf 16175177901) (lf 1130512369261789222) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 7453250305681208459296) (lf 1433739)) (node (lf 7449468971) (lf 94564711350316) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1008918473831350348) (lf 6510223437) (lf 6510223437)) (node (lf 2007221) (lf 1130531064717836382) (lf 2007221) (lf 2007221))) (node (node (lf 729121) (lf 126450951569415) (lf 7453340380972290916390) (lf 729121)) (node (lf 4228309031) (lf 12080070708) (lf 4228309031) (lf 4228309031)) (node (lf 729173) (lf 1080987063388291168) (lf 729173) (lf 729173)) (node (lf 3260709) (lf 7305658325498614562824) (lf 3260709) (lf 3260709))) (node (node (lf 15235063971) (lf 8486421093999130017820) (lf 891817185193279550) (lf 15235063971)) (node (lf 35738356260913) (lf 918834386253217846) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604255219359170596) (lf 1130507969470382092) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359067) (lf 7453160222693544607756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 756683911430455428) (lf 1116985075625295912) (lf 8560145016600784257046) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 1008898681950912552) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 58829979607107) (lf 9150503900445091135552) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 1130514568553513002) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436219409) (lf 7114014727) (lf 8560172043696106668064) (lf 5436219409)) (node (lf 62125695672361) (lf 105564659515436) (lf 62125695672361) (lf 62125695672361)) (node (lf 963886882651390098) (lf 963886875604074580) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007677) (lf 5903633718300100444168) (lf 1007677) (lf 1007677))) (node (node (lf 10403070090) (lf 7527028272577902870556) (lf 8781695105466144456742) (lf 10403070090)) (node (lf 8120623157) (lf 8265096207105371308084) (lf 8120623157) (lf 8120623157)) (node (lf 52232909905995) (lf 1117019159479009382) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211569) (lf 7305703361494888349704) (lf 3211569) (lf 3211569))) (node (node (lf 99517145063587) (lf 136349911810076) (lf 7969885260326791331908) (lf 99517145063587)) (node (lf 13624713411) (lf 1080963973643976758) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 1130512368188047382) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506533) (lf 7969759128750899150860) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 6272586621870053474326) (lf 1335429)) (node (lf 127005338443943) (lf 8264952085320225423400) (lf 1071984262045827152) (lf 127005338443943)) (node (lf 954875284410613892) (lf 1008911876090232890) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032807) (lf 1130525562596212762) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 11543085063) (lf 8781650060673777647638) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 9150666016837537234984) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506990739632) (lf 1130522266477199422) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12147990661) (lf 116557293060180) (lf 8560054952304818077732) (lf 12147990661)) (node (lf 106114751733905) (lf 1008900881242652716) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038939215151174) (lf 14362034262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 8191047997842755108872) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 8560199070791429079082) (lf 4228112407)) (node (lf 32439015923739) (lf 9150620987438333214772) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393488019486) (lf 675614719150833672) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3547567) (lf 8560172030501967134728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 100064886702087) (lf 8781388851895389683734) (lf 4630618117)) (node (lf 57727649128487) (lf 11274764328) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436399685) (lf 1117009263874179130) (lf 5436399685) (lf 5436399685)) (node (lf 131957033582760) (lf 1130500274499485732) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 647185) (lf 100064886734902) (lf 8191246166121964421146) (lf 647185)) (node (lf 792728653582860428) (lf 7084369473998944649260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 7896161338824648720460) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1130522267282505802) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 136348770959450) (lf 8560262117887677497380) (lf 118209782145171)) (node (lf 12282405043) (lf 131952938975276) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 131948912394330) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 7231862342004387381256) (lf 3293467) (lf 3293467))) (node (node (lf 123156108116112) (lf 85768618328092) (lf 8560199074089963962416) (lf 123156108116112)) (node (lf 35738356244535) (lf 1116992771199549494) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095064) (lf 1130525561388253192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490125) (lf 1071931485487497224) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 819747500218302504) (lf 8191120063133374562326) (lf 1122439)) (node (lf 128104447402149) (lf 8855355982071061905448) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047159889) (lf 126450951569466) (lf 7047159889) (lf 7047159889)) (node (lf 62129856929895) (lf 1130522264866586662) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 1080963975456096310) (lf 7969786161343779700768) (lf 1695919)) (node (lf 11879702699) (lf 1116987273641410604) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 1080976068271964236) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 6051162634893771505672) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 136348770959466) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 34638307581975) (lf 864790090541957172) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 131956428636256) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 8560036922513145774088) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 117658213859356) (lf 909831583702794302) (lf 12013887651)) (node (lf 4362477601) (lf 9150503894947532996662) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 1130522263121756172) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 6272586616372495335436) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1138699) (lf 11274616843) (lf 882787995705966614) (lf 1138699)) (node (lf 58827831877675) (lf 1116985074618417192) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 954868680830386240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913489) (lf 1130531061228175402) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715081) (lf 105562445135936) (lf 7969903254934091546656) (lf 10805715081)) (node (lf 91882494649641645491191848) (lf 112161729380396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1531287650685304900) (lf 1008922871475208276) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007277) (lf 7231799291609604079624) (lf 2007277) (lf 2007277))) (node (node (lf 1279055281468424204) (lf 8855193845887406506012) (lf 8560081977201117233194) (lf 1279055281468424204)) (node (lf 8120623145) (lf 9150539922645040398388) (lf 8120623145) (lf 8120623145)) (node (lf 12765696389844703002698) (lf 136354877866086) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375413) (lf 8191147077034557440008) (lf 3375413) (lf 3375413))) (node (node (lf 99517145063557) (lf 7084324435803647606824) (lf 1044942872669454404) (lf 99517145063557)) (node (lf 14161600707) (lf 1035927976699265078) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1130525562327777302) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 8560081960708442816524) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 6051252714582900473878) (lf 1597575)) (node (lf 6715398561535624495238) (lf 9150395800859894513704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1080969471201902650) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 1130494776672829472) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95118293082253) (lf 819754097556504628) (lf 7453205266386399789082) (lf 95118293082253)) (node (lf 11068316686594672508940) (lf 7527082324569524437036) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1062970472097464460) (lf 1116998268758032448) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 1130512371275055172) (lf 974931) (lf 974931))) (node (node (lf 98966516678788) (lf 14228217940) (lf 7969786163542802956324) (lf 98966516678788)) (node (lf 7084346957107568115856) (lf 123156845821996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311441748167) (lf 126458199326806) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 6125039683181291503624) (lf 3162383) (lf 3162383))) (node (node (lf 6509830175) (lf 8855247889082935050268) (lf 7231979457584931782704) (lf 6509830175)) (node (lf 94905178115550791936065562) (lf 9150666023434607001652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034212566) (lf 1130493675550572552) (lf 15034212566) (lf 15034212566)) (node (lf 3227975) (lf 7969885227341442498568) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 819740903148535836) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 3288670245) (lf 8265006128515753967656) (lf 3288670245) (lf 3288670245)) (node (lf 5973352519) (lf 123151745499194) (lf 5973352519) (lf 5973352519)) (node (lf 61030076801099) (lf 137999715794980) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385055) (lf 954863185889493046) (lf 1044919782925271066) (lf 385055)) (node (lf 1062946280693858444) (lf 9150404810258172526636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 138003205521488) (lf 1728691) (lf 1728691))) (node (node (lf 117659959222406) (lf 1035951068658057312) (lf 7453250308979743342630) (lf 117659959222406)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 16643981402) (lf 6510288983) (lf 6510288983)) (node (lf 3440925) (lf 7969732104954111623176) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 10469457948) (lf 8781650074967428808752) (lf 2617548835)) (node (lf 11732412989545260630046) (lf 864791190724673590) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 8560289124092278980616) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 963862688294420520) (lf 8191147084731138834454) (lf 1122313)) (node (lf 97318121808009) (lf 954855486690852904) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098593296452) (lf 131948912394298) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13503521126143666798638) (lf 1130500274902138922) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214731789) (lf 12214951990) (lf 7453340377673756033056) (lf 2214731789)) (node (lf 11745452199) (lf 7896071249239915102252) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 8855473095452583051340) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 7010393326728413020168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738740763) (lf 16107266160) (lf 891803991053746214) (lf 50031738740763)) (node (lf 105015642742935) (lf 8855301945472603127860) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 15435874404) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 7231889363602151653384) (lf 3195179) (lf 3195179))) (node (node (lf 55528357404707) (lf 9150593952646429409308) (lf 972881979022901310) (lf 55528357404707)) (node (lf 12953567392) (lf 9150539923744552026166) (lf 12953567392) (lf 12953567392)) (node (lf 61029808365639) (lf 1130488178931875862) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408225) (lf 7453223273088327909388) (lf 3408225) (lf 3408225)))) (node (node (node (lf 614411) (lf 819749699509993516) (lf 891795194960723990) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8855446054063609479208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263389532298) (lf 116561118134336) (lf 113263389532298) (lf 113263389532298)) (node (lf 1657386792662138960) (lf 1130512369932877872) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812127763) (lf 954875280248963148) (lf 8781695102167609573408) (lf 1812127763)) (node (lf 91882494649641645356941328) (lf 8486457131592242069548) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916741) (lf 116555346903124) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 7969669054559328321544) (lf 3195139) (lf 3195139))) (node (node (lf 10805813389) (lf 774704901707366428) (lf 8560145027595900534826) (lf 10805813389)) (node (lf 434217) (lf 8486466143189543338036) (lf 434217) (lf 434217)) (node (lf 15101305037) (lf 136355548954736) (lf 15101305037) (lf 15101305037)) (node (lf 3178809) (lf 7305766411889671651336) (lf 3178809) (lf 3178809))) (node (node (lf 810740302977712260) (lf 774711500924616744) (lf 8781560015069509140550) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 1035927976967716918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 1130493676758532122) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162479) (lf 7453367388276404027404) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286739) (lf 3408241) (lf 909804095912099852) (lf 286739)) (node (lf 88858040197222780681601030) (lf 9150359772062875484200) (lf 999910174259544138) (lf 88858040197222780681601030)) (node (lf 6778691653) (lf 12214681654) (lf 6778691653) (lf 6778691653)) (node (lf 1071983720075411622) (lf 1130507970409906202) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 963864887586111532) (lf 972859988790345750) (lf 1155085)) (node (lf 94569476931722) (lf 1116985074618499112) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 117660629778496) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 1130525564072607792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 112159514984524) (lf 7969741127546529169444) (lf 10403111059)) (node (lf 132504104607919) (lf 963864884297777196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 126458065109076) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 6051225685288554807304) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 774704904928591900) (lf 8560172049193664806954) (lf 2214846491)) (node (lf 991297) (lf 12080332852) (lf 991297) (lf 991297)) (node (lf 1008927826794610844) (lf 138000118751274) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3440955) (lf 8560145008904202862600) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3391869) (lf 7969714098252183502870) (lf 1597587)) (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1008918473160097850) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161833) (lf 1130514567882424352) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552966797) (lf 963869285632622644) (lf 7453250302382673575962) (lf 112711552966797)) (node (lf 130304007577771) (lf 810742497637990444) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1130514570432561222) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1080981567373705302) (lf 7305793448880598712356) (lf 1237015)) (node (lf 8855301943827363070096) (lf 8855473077860397006892) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 118211661586583) (lf 15033172058) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 720650712538939400) (lf 3326223) (lf 3326223))) (node (node (lf 6510092321) (lf 7527091322972686172188) (lf 7969876242132420296752) (lf 6510092321)) (node (lf 4362575925) (lf 954863182198292534) (lf 4362575925) (lf 4362575925)) (node (lf 53332689952801) (lf 882780302010253320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457353) (lf 7969903241739952013320) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1613957) (lf 85771235835932) (lf 8781397859094644441110) (lf 1613957)) (node (lf 57727112224777) (lf 9150449844055423057960) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047012361) (lf 1035951066443415610) (lf 7047012361) (lf 7047012361)) (node (lf 13355992209000575549482) (lf 1130500274633703462) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1187975) (lf 100064618643510) (lf 8781388857392947822624) (lf 1187975)) (node (lf 7449485359) (lf 963864884029112364) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434573) (lf 1117004865827717196) (lf 62127843434573) (lf 62127843434573)) (node (lf 958517) (lf 1103509466550960216) (lf 958517) (lf 958517))) (node (node (lf 5972877321) (lf 131950455947364) (lf 8781442903887011250214) (lf 5972877321)) (node (lf 12148170917) (lf 98962757861428) (lf 12148170917) (lf 12148170917)) (node (lf 66526963769429) (lf 8855473106447699329120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 6494001586253917896712) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 8855301932278463594524) (lf 8191237178713918963774) (lf 11208532131)) (node (lf 12819284142) (lf 7822338321638029361206) (lf 12819284142) (lf 12819284142)) (node (lf 126459072495778) (lf 1130494775330652172) (lf 126459072495778) (lf 126459072495778)) (node (lf 3359063) (lf 6493929530858903093260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454789) (lf 1035920280117379083) (lf 855766397941694486) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 8855401018067335692328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 50032947060803) (lf 7822338327135587500096) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235982) (lf 909820591069544490) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957257) (lf 123151745236999) (lf 8781505950983259668512) (lf 5435957257)) (node (lf 16040583343) (lf 864785693569187884) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9150666036628746534988) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7969624018563054534664) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 6715371533333206204444) (lf 972868784883367974) (lf 85232590957989897410068490)) (node (lf 855784546461073558) (lf 9150503893848021368884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354006221012) (lf 16107044964) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457325) (lf 8560054936911655288840) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 1116978477548781596) (lf 8781623061066245931070) (lf 88253503491431971867082756)) (node (lf 5033730115) (lf 117659958689846) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 1130500273559961622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 7453232280287582666764) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1071933684510752780) (lf 1106053)) (node (lf 100616656707747) (lf 7822230227550390878248) (lf 1044953867785797712) (lf 100616656707747)) (node (lf 117111747289283) (lf 954868679756480570) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274597) (lf 1130514567479771162) (lf 7047274597) (lf 7047274597))) (node (node (lf 24740957888517) (lf 94567328940076) (lf 8191327228716233981974) (lf 24740957888517)) (node (lf 33538393350187) (lf 1080956277062713384) (lf 33538393350187) (lf 33538393350187)) (node (lf 1495239061920055308) (lf 12885639232) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1085498367919587504) (lf 1130512370872401982) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147990675) (lf 13691347020) (lf 7453250307880231714852) (lf 12147990675)) (node (lf 106114751766673) (lf 94565114265644) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907527) (lf 131955623329876) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 7453178234893030866952) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 810733698726395932) (lf 909820588586516522) (lf 2080595991)) (node (lf 33539064422427) (lf 1035926877187637300) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690001951) (lf 138002266234954) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 882780299124572168) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3506557) (lf 6493992586751244533782) (lf 872488965)) (node (lf 57727112241189) (lf 92366090747944) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 1008922871206674490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915945) (lf 1130534359092019232) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046286980976582794) (lf 12080701492) (lf 8191210137324945391642) (lf 7527046286980976582794)) (node (lf 130304007577765) (lf 9150395803058917769260) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 1130531063107223622) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 123154631229530) (lf 8560181053094384680996) (lf 5838725143)) (node (lf 3959873587) (lf 1116987273641803820) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 1080990361923141722) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195163) (lf 6125057697579801018376) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 918820090991296540) (lf 909823887121399856) (lf 123708011454621)) (node (lf 4094074909) (lf 100062269489206) (lf 4094074909) (lf 4094074909)) (node (lf 123710025212121) (lf 1130514566271811592) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342667) (lf 972852292208951304) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 774711504212951080) (lf 7453250300183650320406) (lf 188423)) (node (lf 7046766601) (lf 8265060171711282511912) (lf 7046766601) (lf 7046766601)) (node (lf 7047159877) (lf 15033172026) (lf 7047159877) (lf 7047159877)) (node (lf 15906480301) (lf 1130514568285077542) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 100064618692662) (lf 8781415878990712094752) (lf 1695883)) (node (lf 4228243495) (lf 1035922479140782124) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 9150593979034708475980) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 729097) (lf 15435874315) (lf 7969849215037097885734) (lf 729097)) (node (lf 4228309015) (lf 7527136372163099492404) (lf 4228309015) (lf 4228309015)) (node (lf 8120901717) (lf 1117015860944126048) (lf 8120901717) (lf 8120901717)) (node (lf 3326245) (lf 7453232278088559411208) (lf 3326245) (lf 3326245))) (node (node (lf 11476983971) (lf 918820093004709916) (lf 7969885257028256448574) (lf 11476983971)) (node (lf 4362592305) (lf 8486421108292781178934) (lf 4362592305) (lf 4362592305)) (node (lf 107598678058756990325784612) (lf 1130512367516958732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391835) (lf 675616915288408076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368171745412) (lf 1116985075893731368) (lf 8781505945485701529622) (lf 92368171745412)) (node (lf 1044931881915941000) (lf 92365688356904) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99739700883462732043010058) (lf 112163071557696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 138000118448170) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 9329000506) (lf 7453376406470775062560) (lf 9731940489)) (node (lf 62126769446957) (lf 7822338316140471222316) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 208915397509180) (lf 6051207670890045292552) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 1286173) (lf 756690505345335324) (lf 7305703380186586021930) (lf 1286173)) (node (lf 532535) (lf 954862083760619572) (lf 532535) (lf 532535)) (node (lf 52232909905947) (lf 15435907174) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 7453277314084833198088) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499043) (lf 6641602578033813061672) (lf 8560181070686570725444) (lf 99517413499043)) (node (lf 14161584323) (lf 12214550582) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 1130514567211335702) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539301) (lf 8560054939110678544396) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7010456384819777716246) (lf 1597573)) (node (lf 127005875314855) (lf 810740298614734888) (lf 8560289168072744091736) (lf 127005875314855)) (node (lf 112163408068740) (lf 105559827677242) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274537) (lf 1130531060154433562) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000833945388945089052676) (lf 11543830572) (lf 6125039693076896153626) (lf 81000833945388945089052676)) (node (lf 33538393350181) (lf 131952670539816) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472097464516) (lf 1035933474257403968) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974965) (lf 1130525565012131902) (lf 974965) (lf 974965))) (node (node (lf 14295474309) (lf 1035944471588290644) (lf 7231916400593078714404) (lf 14295474309)) (node (lf 132504104607913) (lf 1008900881645305900) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 8559982879317617229832) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 7896017197248293535772) (lf 8781559999676346351658) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 126455917625396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913148743045081579550) (lf 1130485978969063432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342661) (lf 8781532959386884407304) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 6272640665065582018582) (lf 9463472261)) (node (lf 2751782921) (lf 7822284270745919422504) (lf 2751782921) (lf 2751782921)) (node (lf 5973270597) (lf 14227767354) (lf 5973270597) (lf 5973270597)) (node (lf 136355080093864) (lf 1130507971080994852) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 253963) (lf 918834388602028086) (lf 909811792493494298) (lf 253963)) (node (lf 1062946280693907620) (lf 7822239236948668891180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 8486457149184428113996) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 100065692762246) (lf 1106010) (lf 8781650068370359042084) (lf 100065692762246)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 5973401685) (lf 136347495776346) (lf 5973401685) (lf 5973401685)) (node (lf 3326235) (lf 7305649318299359805448) (lf 3326235) (lf 3326235))) (node (node (lf 123158188531868) (lf 85769020981276) (lf 972874282441506864) (lf 123158188531868)) (node (lf 96111964126363120197550110) (lf 12214288438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958095008) (lf 1130531058946473992) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178833) (lf 8191327221019652587528) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 918826692289069096) (lf 7010555464011580047382) (lf 1237127)) (node (lf 97318121824393) (lf 9150503887250951602216) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973352457) (lf 1080990361923141690) (lf 5973352457) (lf 5973352457)) (node (lf 62129856929839) (lf 1130525563401519142) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837190414745734) (lf 1116992772206690358) (lf 8781442900588476366880) (lf 927837190414745734)) (node (lf 11879702695) (lf 11543199788) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 1117004865827799116) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 6124949611188743929864) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859676187) (lf 1138794) (lf 882796791798988838) (lf 50029859676187)) (node (lf 65425170161703) (lf 8265006135112823734324) (lf 65425170161703) (lf 65425170161703)) (node (lf 991321) (lf 136354475212896) (lf 991321) (lf 991321)) (node (lf 3260711) (lf 8781397851398063046664) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 1035913683048022044) (lf 7969903271426765963326) (lf 15235113123)) (node (lf 106115691323553) (lf 112162400469046) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 1130525561656688652) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211615) (lf 7305604284502109274124) (lf 3211615) (lf 3211615)))) (node (node (node (lf 106507) (lf 11275427880) (lf 7969876227838769135638) (lf 106507)) (node (lf 58827831894059) (lf 11275026472) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 954868681233039424) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913457) (lf 1130534359763107882) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 1116998270033264704) (lf 8191264183819008819232) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 7896161321232462676012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531287650886656068) (lf 1008922871877861460) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 1941725) (lf 7305586267904576503816) (lf 1941725) (lf 1941725))) (node (node (lf 1279055281669775372) (lf 9150341751067296202780) (lf 7231979454286396899370) (lf 1279055281669775372)) (node (lf 991287) (lf 116560312827956) (lf 991287) (lf 991287)) (node (lf 12765696389844703002650) (lf 1117024657037197418) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3424565) (lf 8560081958509419560968) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499013) (lf 7527046293573482151976) (lf 8560262135479863541828) (lf 99517413499013)) (node (lf 15235342531) (lf 100062672486454) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1130531059885998102) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 7231979437793722482700) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 7010483406417541988374) (lf 1204363)) (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912925767) (lf 1116998268757737530) (lf 6912925767) (lf 6912925767)) (node (lf 8121032805) (lf 1130496975696117792) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479126669) (lf 98965375107124) (lf 6272631660065350516762) (lf 112710479126669)) (node (lf 11068316684945203691532) (lf 7822230229749414133804) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 12885721152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 138001863278660) (lf 974899) (lf 974899))) (node (node (lf 116558702723204) (lf 117657073041494) (lf 8191147092427720228900) (lf 116558702723204)) (node (lf 8855301943827497320616) (lf 1080958476085919788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311441748119) (lf 14362165334) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 7010483398720960593928) (lf 3211535) (lf 3211535))) (node (node (lf 4362346525) (lf 9150395794262824747036) (lf 7453340386469849055280) (lf 4362346525)) (node (lf 4362575931) (lf 131953475846196) (lf 4362575931) (lf 4362575931)) (node (lf 15034212558) (lf 1130494775062216712) (lf 15034212558) (lf 15034212558)) (node (lf 3260743) (lf 8191246156226359771144) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 819740903416971292) (lf 7453232285785140805654) (lf 1155205)) (node (lf 26940786647049) (lf 864783494143279144) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094343) (lf 7114276922) (lf 7047094343) (lf 7047094343)) (node (lf 61030076801067) (lf 1130525563267301412) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647199) (lf 963870384875814966) (lf 6125057710773940551712) (lf 647199)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 116561923440716) (lf 14966972615) (lf 14966972615)) (node (lf 1126034062429536434) (lf 138003608223824) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 963870385950048390) (lf 1117015862219309152) (lf 8560054953404329705510) (lf 963870385950048390)) (node (lf 1482805) (lf 864790088797077556) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1080987063388242016) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 8191093033839028895752) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 7822284264148849655836) (lf 7305793463174249873470) (lf 2885984291)) (node (lf 106115691372719) (lf 864791191127326774) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 720652914045222924) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 8781650052977196253192) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73733) (lf 92368305602600) (lf 8781442895090918227990) (lf 73733)) (node (lf 128104984289445) (lf 8855392010868080934952) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535097922191368) (lf 868410) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13503521126143398363182) (lf 855777395541000234) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473613) (lf 112155286781959) (lf 855771895499833376) (lf 3288473613)) (node (lf 12819226795) (lf 864785692495446060) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 16712106216) (lf 7231754255613330292744) (lf 16712106216) (lf 16712106216))) (node (node (lf 50031738707987) (lf 16644104312) (lf 7969885243834116915238) (lf 50031738707987)) (node (lf 104465887019174) (lf 105565196386356) (lf 104465887019174) (lf 104465887019174)) (node (lf 136904298930389) (lf 131948912394340) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 7305676339897124077576) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 123155772080156) (lf 1044939574134571070) (lf 29140078370853)) (node (lf 106115624206496) (lf 116560447045686) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 1130491477466808342) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 738667310071709708) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155211) (lf 94567328596012) (lf 7969885235038023893014) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 123156577386536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112163810721930) (lf 963875880085143616) (lf 112163810721930) (lf 112163810721930)) (node (lf 1657386792662138928) (lf 1103492971191943216) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1237139) (lf 954875280517398604) (lf 6272640672762163413028) (lf 1237139)) (node (lf 97318524526761) (lf 954857686116761644) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836821) (lf 1080980466318475348) (lf 14832836821) (lf 14832836821)) (node (lf 3219847) (lf 8191029983444245594120) (lf 3219847) (lf 3219847))) (node (node (lf 14832378013) (lf 7084324429206577840156) (lf 8781505956480817807402) (lf 14832378013)) (node (lf 8120606761) (lf 117659824472116) (lf 8120606761) (lf 8120606761)) (node (lf 15101304989) (lf 137997837049864) (lf 15101304989) (lf 15101304989)) (node (lf 3211577) (lf 7453340364479616499720) (lf 3211577) (lf 3211577))) (node (node (lf 810742502000967812) (lf 8264916056523206393896) (lf 972886377069412422) (lf 810742502000967812)) (node (lf 1613893) (lf 8855473083357955145782) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999238) (lf 1130494776270176282) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3244399) (lf 8781532961585907662860) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p39799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc1468e4325eb01040be80a8a5e749ec2488eb11d4a10d4761479990421e62975c8230e3d4b8616c83d707852c1e05c8e7725da2c1c1ae8e5b05920704028834b1c5e4b9c958807b029a052c7658db9007203fc09c85231d9e4b5496292eb00d2030c1138849a5c21c92420c6f300fe02040c2884904ea2102975ce2f2562037407192ea960f2c1c71752ef806e01b20b4c08102d14bb61e083c705b20f82958c6b700ae01641b192d0912b0504445cdf9111303fc09b40b7911602dc113889503f2390c115823d1cb63a2c44483d7078e4916717835d160f050c6fc4895816e089c35b86ad069201140fd81c71cb608c411b8db924823a2a445c3c3111302dc17182d91cb608c474540b7816e02e473b807b0d5a22544448b0f159209e413b924507820f0c56f834b0192035417182d91cb63a2c10387550e061c841ea8e2f11162c1c0dc838725622c42445c88b1112141c2d18ecf25aa4bb40615245879202e473b889515922c3c13b8889016e01ec9224897a5de38ba44ac0b7017239dc03d889515ae2cc413b88970792491692282d925e5225e35683c315da032406a82d91d164bd41ea8e2f112e2c2c0dc838725622cda44bc89925be386444b85070b463b3c2b88ebb0902009c09c52f587860b8c95983c0a5e320cc4075245817239dc56b8b3104ee09e444c8895112e282405b8b2300f64bd418a83d71c5e0f1c06b834b0946491472d82070eaa1c0c39092f0a48b1ab410b825916563b4c3069244a5ef03a496e52f5879202e473b8ad7166209dc44a807b016e4bce74592d9a5b23b0a05cc08301714bc606192ef81d63b0a976c0df01ca4bae6ed8db925d300dc035525d810a4972970c207257b1c1c3ac484f85c60d8a3fbc8290fed05563ac80c30e0e1c9205cc2df050902de05c80bd25ce38bc9758e19031e37e495e80b725d20f1c1e1876b06960d741eb86fb1cb63a2c3a8820725c205540dd8e77109e4a0a95ed2e71c5e4bac70c818f1bf2015c11392ed026e0d7472d822b046e390c6dc8201808a4af20fcc1f9002a0802976c18f01fe37e2975d2e71c5e4b8e04092e2a5d34b9c71780bd016602dc1e183c907ae0bcc74552e7830e062470c8df925cb020496f4155844e02dc1e183c9078e0d2c05e80b305d60bcc1f0876b0df61d440aa80cf050a39dc9708e5b06ba37e40c78e1925c705e40b452e1817a02e4370c1c1040d05560aa8e19031e064c6fc8ecf0b46148c2948ec31d9610f4758415581024b8c970859f1d9d02de05e80b9016e02cc06680d505c60b6416f92e11cb63a2c73b8ecf0382168c2cf815507820d2c10387510ea61bec37f876b0eba0bcc13d86e11c32260e080816c8dc31ab40c7815d1bf2148c37083871621055605e80b701660f2497182f31c321dac0c386fb1c5e1d6c0d7827b02ba05544c152e382d205b40d781071c5e06246fc52e1832e064c6fc8e1925bf041c0b652dd85e64b6e061876b10421c7296cc0ed05e61dac37d871d0186129425392d2a5af00fc05452d5896612bc969ceb124f63aea968c0d1078d4b3e06483c6a59b016417192cb838e0872964c05500dd4b1e02c82e3038e087a404c67f0e1b1c3440452c5819203dc961c3e107854b0601e806ca57f1acc10b8600a57b03d403452bb810205b295cc6b5085a10bc25f852ca56f0fac379842d256b12fc2da52b38d6e0d8a958c55d0dc14abe17383c2a55b1bc418b8694a5571b2c2ad86e083a707440e986bea51b1614946470f8e1e207a954c6cb0df14a9e36786150db94a960ad8172a5471b74360870b102d1c4638892a1904a1bba94fc8270b51145636a841f0a294a762d588278fba1c2e38588270ddd4a6e0e5802aa5331b24370473d8e7a1f0640d87c08e5b1c3c39652978d9218ac36f47cd90661f3294ac0f906394a4e0d785b88f8f20cc3e3477790361dda948c31b060e035a947c025004e171a04fc585013e06b40c2528d8356027c0c2528b85ba0a0a944c6c50a6e137427852878026009c20a528581060724941c2df05054a0602a826100dd49fe2be81b4a4fb0d1c081811c88f30fcc23c527b810a12e41f98480a4f31b341a4527781fe0472308c61124ee182c30c8cdea4ef339c3068cdc8c23335c66a861119a149d693a8faf087e3e7293ad2691f66110c7cd5273823a00940fe527185ee49be3a8926d90421daa935c0cb036949a622a843d1f411e7e3cf88010e55499e21685ed0d7d499606780d30055498e36185d324c31bbc3f4881b1055072e0e581cd0d7d497e02d84b90855497625d8480963f192c3278b1ea4b703d40d952598986035a92bc57d0939495635c852ca4a7129426c525181ea06d2927c0f5249b015403547d590421f52925c0ff023d49262be84a0a48f193c37c46e38d921b8a922c6df166d490e370863aa483015407b825d00d948fe02a826100d948f607c8322a4770b6c3374479810a12e423c52399b5e15c46da523780b60fac21652358b0a1be2919c6e908d215d437787cd246320cc412522f85c20a12916c8170fcf20a43f3522b8c9e271e2be86f88af31ba423485789373271c1cf83ab1371271e4e383a5183948a627284e70055489e1778682a44b1bac19783b5073e0e5a911c1cf05ba0892910c6e90b1613842ba521f8a76133490d46dd8d821b7290ec4cf09a6333a90dc41f08b9) (ReplayFast.packedGroup 6 0x1bfc381875d0eaa1b8410485d90bca3a2473e927b1d02190413e82951c6a09846d183511bce053c09e85251d094c6e6e580e11d054c0e01e806a966b01a405b8b351d054b0e25884b525673a0493d8e7c966b391c98080b91cba0704168822700a20d2c10387550e061c846e5807701c212ac06192b325ca38140c981871d0e38843fec07709561d4c37f87ab0ee212ec25f8e811cfa190424383e908e11dc62cf85a30b6214a4742843d1cf901a605b82e30ffa4c04034931b0ee20f0c1e3835d07c22cd4971931e966b0f24166807b25860a443788691166a19e433b8df31d82063c12a825b1c2238f40b4816f26054b0e1f093271b751dc605b931b00d2089c3fe930101720b8c02c92c307860f1c1e4835d26924d2c6dd8771051a371412981451b251dc66dd804f059a01ec3b8534b87920a4400284a3095612dc44c80d70362167c75f53499bce05146d193478072493a961c2e32585001603d829101be001299cd27b1d594c6e03487fd260202e405b8e5d1b924c6c06f8077044e0b8c99c83c3078e0f241ae8de5000a051414c8da104a638ca98dc7fd260202e417183c706ba4c6c971931680d31ff498080b905c60164034931b078e0d746f281451b424d1607a933ea67312ac737533781f603f495d8e02a6370f8470f83c106ba050c6f2406985c601a49614a8f9c1649ec7074069a63602dc3fe930105c6016437883c3078e0d740348dbb266e0a346e286911ba619e41008d9304922a3c13a8a30a66f013c1e482cd00f64c9c3b8cdd301da12ac3b842f985f2030a993c18f25c636f2034c29100d2282498ec059264e08f407a8de1007601b2034c291079201ec02c804f263a063c504824900d203d499ad337095636c2034c291079201ec99a80d700220214448864100d236ba99ac18f267e4ce298ec05925c62824124931d1b3237f407a803b26694c0e06f803326064d0e04a82f326831c5499ec8230ed94c6e171931b078e0d7499e8de6a67f00e4034533d828a368c039c03901ea01ca98dc3e11c420f041ae931aa6770f54715533380b201b2995c7292643205439047fd85c64914990804100fe4be402c80b707860f1c06b83c907c20d740bd92d705164c943fe822726664cec9958de6a677089c02c806d264e092499cc04f09464cde16393231b621dc6061867905f31c9417c87078e0e1dc299ac2271c0a09240368d98a667089c98f806d264e063c998c2491b314c9e1248d968ffb128c3789327016602f498b931f05e61dac37d87fd265e12fc25d86912662063c6f98def0cf2190462e815d1a694cc67088e0f1c1619e43208a8f0cb609542eb8e16a65f4cb470a81971bb94cb60c781931be94c9e9938de7265a094c994532d80b24cae0369329828a368a993d32509460014993825326454c9e02c806d2645001616382f325ba1dac002804f00a61bec6f28ded0eb649ec13e86411bdd4c9603c807b1c054c8e07680e51b614c86171807f25f21bc415b83c3248a4b5c1f0531f9c0a063c6f353179c06063c6f252d780fe05f496b5315a62e00dc98a531d847a381298dc1431bcd4c6628881328e6720043995317844e0b8c02c924500d24c569818e3504923672981c23d0486368a922c0f12585222e13a8a34816f1bc405b930300fe222c97382e3248a0adc97cc1cf0511491697382e3078e4b9c9709244a5cf222c7218e5b0456222c7218e5b037a014405b828b0de24be405980bd25ce38bc9708e8b056e0b7c1e383c3261f0d2c1e4930ca5f3222c7218e5b037a0144981807f25f202dc9878e8b05b20a9473b807b05924c541e3834b040e1d5440a92b10e42035c25180c2a62b4c3c74592e1112d4c46184806ca61f222c7218e5b037a4c0c03f80b705161bc417582b705be0a2401292bb1c3201e4987930901da3b0a987c2df260601fc144801b25f2128c06b53098586014406192dd0e420f2438183c10eaa0d2c10348958dc20f241a583c09117222c1a59303016e0ab474593091b72013444a8e2f055239dc16092f905164c441e182e31cb608cc37087510df64c3a988d303112a38bc0bd8e1911160d2c05b82ad1d164c246dc80e5009a0aa473b82c100f601fc97c828b07920efc9588249261e035c37d84a30ea24b74370818f1cb60d746fc417b82f605a2987c24901ca1dac17983c902fa06ca445d303016e0ab474593091b72039402682a91cee0b0414583c125a20f1c1e482e31cb609240e082f30ed61bec3a8820706a2222a984d3030082015497c806a912b4c2406882e31cb622549888db8912b4c241718e5b01a2225498180b7055a3a2c11982a91cee070402880e905820a2c987531387aa0bca988d303016e0aa473b81c100a20ab474580e903360b0402092f9051601a411392ed261f0f541a5930d85e649bc103530b90421d42984c19b260602dc15692c2a60f01540345303816e1bc49818083260d4c0e05b86f126064c1e15d80b726024b84717814b1b7249060229240a60b208c3975303816e4c0416c82a30512005401292bb016e4c0497086b70d5a0d24379818502394c0637892ff85720af404182df25f54be605b86f1018a03241e1830f25f20ae497ec2bd25f7072414452f9816e03241e1830f160f03c41f040b7817239dc05b8b0725c23a2c1488ddb01e202e473b8b0725c23a2c05b82911bb6)) (q (ReplayFast.packedGroup 6 0x19e4729465985222cc217ac0b700d24b9417885dd24624ba49928771058e089c02885d905ea49ec62b86611d723adc145828d052212dc0c98e3b1ba209846d780e501861c8438187550dc20d2c96792d725d90bd605b85e5038201443b882c7044e4df432c827d0eb61d7437d86ff0ed61d4c370834b07820f2417a937f8cf23aa232cc0b70bca196432a8771044e1bc43488ea91a76318c076815d26114df605b85e50bb23abc3b882c7044e1bc41468e3904c21a447549323095619e49bd827518c54dee0e080511a6a31749bd815d0df6030c3b5872105f61c0c1e4875507824dc61a586e0a46337fc70785e524f6382a2eed2e925ca1dc405b86f10c8217742f086911af1178633c8e108bbb02dc97482f100d248c432093711cae315c72685e10bba36143208d390ae64df41c78c5ea6e71c743ad827d04fe06fc0ae8e31018609840728d9ea46302dc974864105e21dc42f185df0bca4dcc9ba828f1a7215cc918937d8dca203c1ca8c5ea463363462b8d90901f1aac3779231101d4dee38e875b0186057414053799d52315c75f53779b9e315c6eb53758bb2177c2f186410de21b945988d3918be0adc0f88573072a076c5cd8d630d8e1734978c6ab25e21f929b9c0b725d219049b8c5711a714c8693085cc905720ac37752e9a5ca4c9417880b70ee20b1c11380691c8a380c02885e51cca49ec62b93211cda39cc25881930ae2030c38e871f0e421bec37f87030ed61eac3aa92e9040e0d2c1e083c905f6195469c52e98bca399493d8e6d09621bc400584750caa1a4469d4b2b808202a2178d2e5016e1dc4163822700d22cac93d8c5705e20aa47228e731c0639b425b807d2642014462b8e7303264ba406192dd0e420f2438183c10eaa0d2c10552e998ae39cc2b8819300fa014497480c32643036407293031b414ba6145807d00a21c7c39086ff0e061cbc3d58755041608241a5800700164b3c1e3816308de03340b78483012602bc6e442a981060b7c14282a926022e0e02b8931806e4d92178cb2b18ae4b9405b8771058e089c03482f10cc219045878dff1262395a587c07b00a207043fe827d0ea6254e411875c926302dc03482270ee22cac17886610c8212c4138807b058e1bc435981930ae224c46968b0f0c0218bc15b81f11a6e09845c1932306f64b72330c07b18ae49ec97280571c1e393c75b8193038212dc98480d90cb7039406f8daf25d23742178c07b18ae49ec97282c7044e196c33c82f10cc2383c7278eb7032601443fe84b702a9253699087548cc3190475f866100a24dcc4984661844e12c432086610e061d543fe8e528fff06bc1f046618ffe198232dcc5725ca0b1c11393710962190432d87ff0e061d544a68e5700a21ff24a6c2270de2254c347862d129a4dd4696495392a634d49bac7fd26e715c46ff537180f6315c93d92e5058e383c7278eb700a21ff425b81930eaa1c0c39080c301da3aca62bc4bf264d2cae03486b30c0e315c595935d98b609d46b74b2b98ae01a49ad86b30c0e4b9405b8771058e089c3788b2b1bfe1ff43a886fb0ed61a4470880ed0cf24d72595c6f118ae09c459582b700f601a43598607016e1dc411386911ae619e433b8c5b1ca63aa476081c1096a0984991930902ba34ca595c0690d66181c595536f896a3aa29b6c18702e2030c04b936b8e3a20843894c5798ae01a415493699b4239949b3c4411cdd0aa604182df050a0aa49804c5780ae315c04182df050a0a24980801526cb03bc035535980fe00dc054530380ae34be01c806a98af02dc73284b525ca4c94034935b0d66181c02b8771058e089c37886911cde03b433c8d2f18ae4d6421a80c92606398a9b1c4b1096a3a9a384c0c30e121c9a9b0c70326bf1c8406142a980fe0b7c14282a904c94d6697283c3078e0f241a582fb0ed61bec38e87510186082c9ac47a18eb21f6c3d0535d9ad6315c13a82f6a6b701440298e4ca6b305746ff534f8976168a994c1bb05111ff60e082088ee31ff43b880d92652015c974934ea6af39f49aac5e526a70fa4210535180ae01aa9a7cda32693039c74153299bce4ca43fe877101b20154974531b84ea315a96fc6b706c60f841e052d187d2144421047718ffa01fc0348e47016e4d3c9a88e5d26a6034406a877125a24c6a3b8c1c125860b44028822725ca38143b882090baa179473e927b26923a0406186410e3e1bfc3d593271d0e15c423a83e308591dc69728e0525860b4402887550e061c8406192df0326388474387711d054d4e0348e47016e1ff49a88e5d038201fc9a792c305a2014411386b70d660f1c1a592b1248a0d8c10380d725ca1d5470287030e42030c0c98e87097e12ec3038e7d1d0217943208c5502ba34b29a8c07f05be0a141548289002a006c922806b04c94d3e03c807b1c0a397495d82df269b0094144531b9bce4b0c1688051044e030c39087030eaa0d4402882070dc206ec72e82df05114b4603f92df263e2cd60bd8e208ffb02dc96180691c8e0b4402882272602372c05c80771cba2cd41e0931b25a2030c1e380cd01aa4b7c71087fd1bce4c7c0cb81691d0e4d2e0d7859e8ffb0704168805125ca4d247028e7d0326179474382090ffa3a0a96fc1870312381496f8de6a6934b9470281931d0e4c9e29485a2a5a34b440e0807705a20144113871f0e42) (q (ReplayFast.packedGroup 6 0x209637886908f0b4e149c78785106620941d18d8327014e8674884b11d352e6636f8b98a73b009495d539983760a1a9c7d38f270a4e749cc539f8c1a32aa9cccc0727320ecc35b835f04a238141ed83cf19594e769c283b5195a4e641d983db04a24e6e1a68dfea7331adc6fe9279173607946b1539187022e6a9c7c3a30d5a1adc372839907360cb45cd8349270a381c9c5938f1b324e441e1538fa7160a2c12e8e0505224e3c1e15397851a37f29cac03701de49329c8d39107ae4e4e0a58dfaa7230a2c7028291271f36f49c6d2d707c14e2e17382d900094b5e07892d68e231c443c253818dca1bba17cd33705f2282298ace030c82383a17cc2eb05f201a499b92b1046208f41248e311b3e00ec03692c581ea4b1217cd33705f24c54118823d049238c46cf92c980764b2291cd2391b314c761188e56a62b4cdc50442f985ce0f0c1e39337256202e41ae93810cd219c410f86730946130c01281c725764c949978a09078e0d7417583c307c20f2498e9315009e08f47198dc51c7a0b0407082f8a7030bac1f086b50bfa17cc9c4853114124c749c08b0b0a22092c75753898de2130c34a866ca70703f4154538184963b3299bc2eb000a0b9c1e380b905fa0bac00282e725621adc1a5836307860f241f09337098219c42f8826d04ce03d4035c03b00d54cde972932526d2089c9ad933701b202d406f80ed1cde4e0406784bd09864c8c7298dd31c223afc7598ea90dc200dc05683e90ae21d6424187db0f5a11ba9c0c6b30ce219b43168602a6d30b041618e44a66f4d1c11382f30ede20543aa935b266e1b849b45337a702393298cc4c30b3d0bf6175800505ce089c95783c9078e0d2c10b835d0cd219c433992ad0982130c12a825b26464e0c17e876f102a1c04394931905824e2298cc04f1ce6399499b819726314e2602782e70ce2130c26084bd00f64ba4997819725763ab46da8e3f1d6e03ec0df8031270f0fa400653839be637b42208d96a6eb00e4964535d81de4d62974c6690ce219cc25182f8a4e30b9c161805103824c2425186710cda175433992710ff937866f08ddd030e377a37dc6fb25d23722940c03b25014d2e0a08deca67b39b493d8e6491170704984888b15254cae04182df050a0a2414581bb26114c5e0e085e504194b7e02886e1041617947324deb81862c3e4a686e0955720543aa4771845208cc6ce46fb85320a4471946619b5e49ec6d5465b896212d42eece4f24f63932154c04f01864cac099400580d202dc1138771055200142ee8e4f24f6393425a8de3009e4e0c16386b706c64b7c1e082f10792035416f8aab1c8a01ec061871d1ca61bec33c876b05f517762ee82a9016e1dc403486b70d664ac41b183c1259e0bc406680d505be196c93d84810c0e005c1f686611bda37ac21d806b1b2d1bfe07680c28cc30f2411383510cc205140358da08cc3014416386e10ea21bec3b586ff01da4bd42f28c008cb701a415486b706c60f041e492cf256201442ee8005016e1dc416382271bde19841a881c1040e1d4437d876b0cb61bfe16382f304ea2eda32cc8330f09177615480690cb21bfc2ee8de48dff196400282a900d202dc359866124f6181c37f85dd1c891bfe93d86b706c60f1c16f93171cc919862ee8e6c8cb3001415480b70ee20b1c11380690d6e01ec1b192df259e19646f78e4f009e07041a886e10ea61bfc3ae827d05160a4496b8dd08cb301a415486b706c609c400280b70ee21acc93d86070cb22c3c6f1866104c205146cf4b0f8d6649ec3038b0ea62f1794918c35117f92c3e1638227246237b42f2935d161d48c635b836306a2301a32cc6b706c61bc43478c0724620d4432c52f5a4f63aa2918ce4f1cb249ec33b8e4d0bae35aa6fbc0e901ca366a44ac1c100a209f43ad875d0df61bfc3b58753112a0bca6f0c189031e37ea381c75d267a0bda32cc6f10d661a3c3008df70cee17646b54005a46202dc25882a90ee2089c03486b706c64b7c1e092cf05e20f2406682df0e06379432c80051b7605ec6ee931705160a3497a8de0a62f1904163822726ea2c3a32cc0b7055201a496f82f105be1c0c6f286410ee24c5c0bd93010cb236ea98bc0b3016e0aa403482f105be1c0c6f28641246212c403e8771058e089c3788ddd0d224d2c6f9470380d20aa417882df0d6e0d8c9188771016e1bc4381818f06a24e1498b86410d22384433c8c02a70b040495d537b82de058a9a5c67926f51c0e03482a905e20b7c9188051016e12c403e8771058e089c1a881452696368437087550e061c8499180c2a6974d1c96f52e9851a3712918c0b705521dc403486f10d6e1acc3568de30bba391432083630cc205146cf82610d1e180472c86df0cee35ac6bb860d1abd2aae0c781971bfe395c9a581688cc3391437886b70d5a0adc7188349051a2aac1b58aba8bbb0b7c178c6b706c60f1a154c06905520bc217ace4f0bca3a9a178c2f125ca02dc3b882c7044e01a4378932525d2177491882f51c9e49ec9ad8e4d096a4e0c33086550d224e1238ac8230e294e1669d8c6304ea05749b9d2db05ed19860348771270602dc93d8e4d0bae39643309372a70703b47295373816e01a493d8e4d096a4d6c3b882c7044e1bc49c182f70ed61bec9b986911a694e0e93d8e4d051a38c413093819b3e4df62208e528cc3) (ReplayFast.packedGroup 6 0x39c6f5945d1d6d37ae75f8079094a516c73982c91bd5516e75f84a508ca01e40a986f30de2020c142932b1d0e0a9497083091bae12740c2848712d94e1e03c83931ce6020c99b82e128b20a2472b8eb7037607241678e3f045a00c475f804d01ce12940aa80c30baa1c7c338882309821bf49c38eac92eb015ca2a945b286a0b9c1e1857102ba01e437986f112ea4c24a2ec085097a11f424080d70cda0fb418d924509414c2675984a9261125d6a2d94550ae2056c0ae8975286612a4a2c8eb2a8b705740ad857128aa12cc4ba945b05ce1104749545b8de201e40ae857109664c2404284bd08fa1bcc24083ed0942015c06b80f3088249147495309809a3a4475982e701ce0f1c1a5835d1c9e0b24424c1c1046e2124061497580ae1bcc3788975010a12f423e9459090239841f682e70942035c079924492eb01e40a986f30de239b47488eb301060b7c99b82850786039c1448e4f051606ec11b93091d020a9418892e10612061424e89750b6e25c4268896ca8ab15c40ae807907265154a198083266e0b8414481bb0392515ca2cc08305c20a2401484bd0901515e0268ea71d66393c71d84c101ce12a4167822d0ce217540aa545587265142a29c2e11cdd51462b8944f010a12f42408029088239bc1708288a89f1104759544da7ba3aa2a25d3f71d2151266f48def0a265072a23c3931889511639380c2a8870e4ca0b54419bea15c46f7543f9d9e15c4969543d9bf212c46f75439a76e39949ee9438a87750ec16582cd1d1e4f7474d543ba76e398473293dd27b51c0640a8700a8734cf42588e76a8634f6ca18534ba6963892a1bd3dd1d5a12a475454359d1e3a5c93d85711d2150ce99e85711ce550c673082cd1d355046a088e1ea85f10ec1f68e8c9a2b144468a541982965062a16c2590d1950ae9db9366a853169c627542784460c741a583c9076d509621d8ea4a8471ad42c4841d0a62311461d85710a2237baa10d3a5283f4c5470c541d8c8211d24edc57113b54f6e16593daa83710ec7315419828a377aa0bc64118bd144e16583930012002c0b3846d0501143607e85710c7a059c2cb83910a2614344075415a4f63adaa09c511055150460a08de4a6c74d8c75884ad1d75503e38e80c2a81b0f4c1c98ac0a8174f7c1628e60a813030c9b9871d10421dac9ec8e61051a38daa03d3251c0607040aa4a8f895e12cc54754059d1217c473e540382e2169c4b85401a8020b441698e48a803396c1678e9aa6734ce475b4ea389023ab41f6843b1d45143e1e98c8e8a17143c285880ea7ff398c21d933ca7fb110474753fb86ae0d4c40753f98c8230fa0aac15504114fde3208d38a7eb08dc10453f38eaa20543c683baa7ab12c425a93d4a7e34fb410553ef8c8239829f6d26f05f5204641488110d554fae0e08393051609ea9f4cbef27cf0ed462253e587260eda9f1c5d50ce14f8673b93b51c854f7e16582c11cf14f762fe8670a7b70b4c73b53d987a60bea96ac4b725a94f5e4a6820a9c5b38b43448e2ea7ab389c93d8e24a7a720043c753d19c3e4ed470d53cf85160c729e6c4af01854f2e16c83c6a7932e6460d52eb801a030c97586fca78f1f6c3b153c58d1219a297dce351cba020c97d53bfa77e38629dac1c927694f0e2928606a783015c2918138a77f0e4c73b4791832201e43c842a580fe0a941424791876e05843c887db0e694ef69b580c2a7771c7c06153b99cba0e4c73c53b781064cda9dac08305460a1a9c7c6b3271d4ece1c9827a8aef13842c58576a763016496553af85b20f0a97cd2f901854eae33186f10d194cc616a82888427084c9d58e052662084c1139374a757084c11393ab00aa4eb601c80f700d94eae9d28d98a7534b849c953a78d6e0d7a9d2c06504254e8e3b187db0e354e7e03f80f3055a2caa9c0d2e11c091c2638487baa66f073c16e8288a6530b5c10e52f990021c8a444c05711111c3e38787c4a5970b5c965526da70a381a656c5f504451f3e41487ce9033206c40c4bf78e4a030a59cd2e12601084e1098a928f7f4e146ee478590521efa109c78516722fdc1094c038de219b4338862d0d292fde601898285fb19e4749421385fa381c1098bf717330f245cc8c5e97ef0bf4703821316720f6c656475b8eb649b4179421397ee0bf435b821306bd35be33c8c5c97ef0bf459c87851ade2fdc6ff4d6f98064be46b782171662381470386ad0de20adc12a83db0dbe385c1e78c99273e32826b7ce051c0e0f6c1e78cad9732306a5fbcb3905fa080c1ed8bf698071bc4041807f057222425fbcb391c0a0bf4703938105fa381c35b835f1731225602886e1040e4ca470142fda7160f0c59c8785270a381417e8dff0586014499b930100fe00149c583c9256249141e380d7069612f47078e1100fa03b444a82f31c061dbc144881503761d5410342fda66e4c0403f938b25f20bf259cc78516724e2c598830907852ce662f86b71672381c598830d06122e646bc835f04b2085c70b8d6f0c16358a5cccc07076a32b259cd2e516720c245984b3996720c345984b39995a1adc1b08c5f16720ed46034b398d6e0d843568de917322ce412f86df1d322fdc602861918052ce635686b706920de459c4b998d5a1adc1a8836906e23924128825906922e629c7c6010c06130433647858f0a317a9c0c3cf1835)))) (q (q (ReplayFast.packedGroup 6 0xa42f182d525e60a1a996c0e526914bce0ab814124f61acc303808509020fb423e8ea313cb1bcc37884a10d22029c4f2815b18be316c32a8c629d475094758409b8bbe026c9db942b2865177e07280db01ce39bc74182a51ba5026e0ab83b32802050493d86b30c0e021496a819300f2013437880c30e3a208438985df0bc60a14144828b005211fc241809b02b6317c62d865518c61a441528cad13d700bc04c409b89060a2c02680c30e3a208438986b30c0e1bc404d8cad054a029c34889e593d627a432a89e4995b374c2208dce8bc74d9ca1945df810a01e473b828505120a2c01481c908fe390c24192f3006202646ed41c581861c8440a875502aa082c0e28357101d15be62f86b3064a318c12c86550bfe316a0a0c1570ae215bc96a819300f2013475980e702820afc061872310021e3c2ef8e6d0bc63a4417182d92716393c740863f8466222a2f1c5711d663aec37883930bc60b5c99645e38ae23a8c75d45dfa5aa01e40c98eb301ce013415f80c30e4a1f6c40180cd1d76363c37286f105be4cdc16a8e911c9e1a44740867918c6197c1c8838d02bf178c2ef880e828315c475980e702ae3aec2b792d5032601e4026815f12ea39b416680c30e3e1c843918823102a20043ae87550f1e18fc02c8cad1d220f1c034835d25c20504a204cad9d663aec378839311e6035c65680f9265b1a44740867918c532b675986f30b6e50a4713463f859a393c31f8e91078e0d2c996463f9c9e07041668d8f032601e4372839304f60a041dc83bd075218fc9fd4975809a020c99b82891c9e006c01481bb03920b4471d822d02aa175421682f482bf15c475980e702ae3aec96a819300f2013406980cb098a10740af8e6d059a030c3908723102a20043aa878f195a50d41e3834b265a393c1ae8974a65b013411b86e0995b15c475d82cd1d66064c378839307720ef41e4834b1d464cb4348868d04b232b2996cc630cf219d47408eb904b20c92751c39303260b341de857118070d34727415f81a6033c0ab85711d764b540c98079009a4cdc1448e4f004a06ec0e482d11c76030c1168721102a1d54103834b026e0f1ca2083551d21055e6018157010a49ec25e8ea282af300c75b85731b22057c03c804d0dca3afc07384a502ae035415f82db05ca0b9c1708e871cae3a5c7398233038206440aa80c30baa1c7c390866710462054339875d0eaa4dcc14086e1051e190c9fd415798063adc75f84a501ce01349ff866d0ce6055c7399465017a064499681871d2e38ac1e383c325c20d2c1ae83c91d0e395ca33c23305f649bc37054658ce217546018eb7094a039c03c804d08823ab49ee85f11cae3b3416481c128c708ec0aa41578cda19cc3388c031d7e039c0af8079009a1bc40419337050a0a2472b828b0036072406b8e3f062608b47438695057a0b0c9b9862d013a055c4b453ff98063afc26084411d5939ee02684b326c239ea9a5c0e501b6372a73dc04d0eaa10ec7258e7b038208cc10453098ae24ffa601cc0305ce516c60182e505b60afc06a80cd0ade15c40c9815f00f24c249a59423a4f612041f6942328bb1104a28c44d1d39508ea308ea8a81308cc0aa534b809a1b946c78eb31d02393c07384a9038208cc06181550e3a1c7c39085d51042208c40a86670ed61d743aa867305ee0a04103828f0b824fea984cc0305c215c4a284c03a696057c37986f12812508c984808524f611f42408029003a005c1f680d7094202840798c0303f65174220946188763a7a984d4230ce219b40af934b281215c40c980790de63a449848eb30786518497094550b6e389c474c5a711d1518637886950be60bc20a0c1411c4d51569589290a847057c9a594090ae2064c03c84c1097a3a9c9849422a81315c40c98079281219b4a2a945928bf39bc220933ca8ab3a447598e6d0786039c2548083266e0a1472783111d0208cc995540980f2054c37980cf094612f47488eb31cda0f0c0739337050a0a2472781c91c7608b49958e81054a4b841848dd11c4e06140b88968a70f111c73a534ba8120ecc37986f1270e09c41659455010a49ec25e847d090219b43388029003a005c1f6867301ae128406c80f1014203cc60186950be607eca2f934aa8ab4e1c16594090ae2064c03c804d28823acc07384a901861c8440a875528aa19c42ea84411d4e4f74727835503820832a2bcdd105725036148940ca813015c1d9819300f2013437986f1270e09c41659457010a49ec25e847d0902035c33686710052005c1f680d90ce6128407880a101e61a5460185f303f6517c7548e4d1c4a39f425482332811517e0c98079009a12cc2208e3d1ca638a4741822d2811515e2b8819300f2013475980e70952030c39088150eaa515c33885d508823a9c9ee85f11c9e3ae411d87fca8af15c4a2aceb30982110475353878ae2064c03c938728b25146a28933ca70f39b404193370512513c0dd81c928ad057e0af9387028a37d29c3d455270e0b9ca2dce93088250d29c3c6f1270e021425e847d0de612041f684a1002e0074014945924f651540af80d701e202840798c0303f65044a2e84411c7a3a4ca2d8e82a8bb50d471c8e7d28b70a3417c538782be25d60a2944082bf057c0ad815d00ae25d49c38e9705ce0f1c1ae8e57046e0b9c1e3834b0786013437986f11d7e) (q (ReplayFast.packedGroup 6 0xa2c00d81bb03920af40af84bf0b46167c06b852101e216e20afc721102a1d5438e88210ed61d1c169804d0dca363473e8e39046600c40f3820905e6081c19583a702bd056604182d300f2064402680c30e4220543aa879d083a056472782f51d0208cc104820b0376002c1a58355051210846f780d10a0e04f20acc07926fa0fa4041804d01861c8440a879d0bca110421085070b4603541448e83037650220a0c08300f20134061809b05aa4ed4152828505120a2c00d81bb028237140ac8ea69b8b1bcc25f85a30b3e035c29080f90b71056638f88230dfa1c74410871300f2013471c8dcf006205620a0c079009a030c38f88230dfa1c7441087131b8a00c49fd8e4f1b8e0fa40a053fb809a179411681549b8b1c7c41186fd0e3a20843898079009a38ec6e283e9005e05060a08094a6cf0b4c03c81911c8a4d9c7328c57097e4cb46f2538781360d5c75d938727c7129476153879cee020c99b8e5b076650040c880790bbe3ac462b84bf1bf24cb62d180fd06aa141c15453098e4220543aa8e7701064cdc72d83b3280201349f082d5045a06f41448207003600941a58355026e37e21abc4c306ae4edc17293dd0ce239942f9938686af130c2d1830513ca0d5c73d8c570a4218fc965ce71028e379273dccad1d4e36462528ea8995b12b42538eb293cb0b141678e4686af0c14261819100f201340618721102a1e743aa83571092399431e82e127c5212626185a30a0e064403c8c570c7e39140ab8de48c7f1bc4170866d0ce217c434a463d809a39347328e7d01060b841448233037608221abc4c30b46141c026944f07d210842ea844128a619c2182c4c30b46141c2cf819100f21bcc35982db0cda19c4344860300b6315c29085b901f2035c0418e6d1c8a39bc6f282cf094a055e07e83550551026e04d815724f63ab42208ebe82af055c04d8ecf1d6e0c1407180e501b638ac7438dd725c23a5c15283568adf181c233c5e518a90a9616a82a4860b055c04d8ecf1d6e12c41828e97072239cc32084671cae01a4970814b1c55119e0ab809b1d9e0e4473982cd07723a1c002823315250ee603c804d05b24b841e38e2b0696061c424439180f20134041933705be02e472b8289078e0f0c14582d1037607241a583c91c7e08b410387590ea21f6c41087250ed6030c17981871d0e4b84715430582ae026c7678305276e0d5ea218e72860b055c04d8ecf096201e40c8804d05a6030c38f88230eba395c1828e730c820e4c0e08280860b026c72b81571d9e12c403c8191009a0b4c061872310021e3c2b98d910dca0c14743823307220ef41dc8c5f06ae0d4c1e6863d101d0e4603c819105a60e441c6815f03890c16041871f10461bf438e88210e26026c03c804d05aa0a9414282891bae0a2c0dd802f02b327ac04a846702830564006409b8136055c0a083050ade18fc034945a8c7f055c04d8141060a15bc9fd85e39d26175e0a593088adf064c03c83930ade0b5c996856f05ae0b2c96a804d0186178c39188010f1e18fa2b7d27b0ade03940738ec31d062794073805924f63aa40728e830baa175c7608259043e28d40e382431c7927963598c5b0bfe09640318a348adf0b2c13892d5009a030c39188010f1e15bc2f1863f877218fc1e78e828c7f49ec378869118c619e42208e7c8adf4b5402680c30e4a1f6c401872310021e3c02c927b0de2178c62f83bd07720d2c1e4856f0baa1954111942d18c515be02c86b30de2197c62d86730bfe15bc12c80f325960aec18f4305813605040ab8cad060a18fc07280e71d260b64741463f82ae050404d8cad060a3a6c04280d509020fb415f927b25aa064c03c89e505b218fc73d8e4b8bca10ec72549e593ca50d2182c08501aa12041f682bf24f61acc303827125aa064c03c804d07660e4c17483050186039c97a8ec32807316c96fc5e51ca50c1615f86b30c0e064c39188010f1e3a8c1de8c5b18be1954631945d060a28d41028e52995b32b496f93ff81c603940738e931d064c269708e28a5bf026c0ab8cad1d360b340a0927b25aa064c03c804d01861c8440a8755261218fc22092de8c7f3a3c7268e7d000a18fa984c15725aa01e40c9809b195a3a6c166804d01861c8440a8755028249ec98493fba4f611049b0ce8f26934b840a58e24a6134b7c75452f38296387296fc2cd009a394c74981c10bca0f1c1a5820c995b055c0a0927b0d66181c04d819300f20e4c16585e318b632b407392de995b4b5402680c30e4620043c78cad077938c61f680f3094132b693d86b30c0e316c65685e526f932b61a68e4c8bc749ec75885df88823b0a04dc1570136177c9db8e6105c60f1c034835d25c250422efc09b028202142f185df01aa0b7c240942f2869279621d8e8c8bbf178c0ab809b1d36050404281530de6177c142828903922794a0082c705a20f0c7238e311ca60c2415292e11b8e16dc0c28e1d0486500a4f2c085051200a423f8483050a0a2c93d86b30c0e4b540c98079009a030c38e88210e2627ac6568491054a279296fce530bca3aa274dc0b71d35178e04d814124f6055c96a819300f2013473b8e451cc20b4496f85df26c2178a96fc141010a035424083ed2611178e3aa82d1078e0d2c11b92de81370504042809b01aa12041f685e3276e506ca1945e38282021404d80d50902) (ReplayFast.packedGroup 6 0x178c0318a311d3e4d240349424a693018c2f1809b0b46167c0a08a311d3e3a6c25593b70a0e01e437982d7284a0f1c970834b06ba508c2dc85211cca37b416693829d3f1bc41728ebd0cda19c474785f326921a52518c1410136178c2d1850700c61bc474f8e9b09565094a02869101b20014a148c570a420bc416f942b0cf250b40c7815d1bc608cc518542d895601e40e184570466222c738542b80f2054c723931f1bce03f41a882a8a8531bc43488e4d1cfa08cc33c8a96a80b167c2d186f30d6e0b6497083c70b72148c1b14e9f8282178c031809b0de23a7ca1482bf0cda19c434a86090be250141618e4ca853026c03185e31d3e0504a1293f1809a1bc417383c3078e19b433883c9069619cc34a85d50c1217c4a028e4d04664fc2a12c1410136178c2d1806328073a3c62b85211bd2051c74a4e9f8b3e168c379857305b6148433685b90d124b843d1c4591d3105062f18063028211043d18d8100d23a4a6c0c6f11b011e8e22081410bc6018c04d8079009a1e8c74d84b525be03643ce88150e42030c0ae841d0d66181ca0147a3888205042f194250f4612b421d944f010a12041f68e9ea84b394c1618e828f4711040a0809b0bc6168c2838063009a3a4c17383c30cda19c41e486730baa50947298e83084208cc3d182fb0f261dcaa12c3e307d24bd4759542382a6061c6f08e2306ba0f1aa04d3b71cdd4d869708e92a5bf4b7c1f183e9289e4bd60428480a5bf12d42d18507009a4b7c21045e380c6026c37884bf09863a6c2f18e8f09224bd473e869100d2001433c8e4d04662a5a97ac063013612fc9b085e380c6026c2618e9b097e1acc2208e9302823a0c03480051ca6181c2f282331519050603184410bc5036616382d11c8d018e04d814101b2039406d80e71d064fec1c98dd300fe018c248941125ea5022a0dc3550c822ecaa04c4910766162435b8ea91d664de495c8e5300b60d9c1aa81c5176619047614491897e3aa2031c09b0282038c06d80e71ba601fc0728e8327f60e4c06c80630b3e5044a04847d1c5212442d88ea0a823016416b80d680c7026c25d8062a81310742b9856f9d663b0c320856ea7f7374c1528e6ea7bb39dc1528dda8ae71acc2b940638282039c06d80e50136130c0af8eb31d06374c1528e6f072619042b780e501ce3a0c0318447145e0964760456f883a1acc2b78e52a70f1bc42558d8125a53ad604284bb09020fb4a304ea1888a10ec75041418136050425d808528453aae042848107da007423e86f105ae035c07992489c97115c75541418136050425185a3195a392c7538c570a423ad46f74ebd85ca4f72725c09b028232b425284a30b46162475485212572051c75e43cd87a6306a0e2c6b305b619b43388dc5079905060a0809b038a392ca218ea718ae12fc6f785a30a423ad60a38eb49c9707140a082cb0136177c2d185071d0a4df40e18e4b02ae4dfe7538c571bdd4df617286711d5e4cb62f993889d0b177c2d18eb11d0a14840a38eca9d5f0b5ca2693dd0cda1a2422c8eae9c97026c2ef859f0b4a168c2838141059601e40c8804d01861c7c411875d0e3a20843db83930b12070c0e0828108d2055c7428e4b1d46199c339925325734de46f94ea3809a17540aa823304765012725c2db1c953a167588c571bf1055e0c8807902ad392e2ef804d01861c7441087b707661adc7258e551d62016c62b8dc506ce37e41aa88b49cab013433686710d121754a318ec09c97177c2cf85a50b46494c33984570cda3b2c2908eb08bbf12fc2618eb0838b05040e29443289d0cae11b8154838b026c378832b038a177c75d84c31b030b9433686710be61a522efcd8105ca177a0e2c32b02820b2c03c8191009a030c39088150eaa07147278e8104660d3437041c582820b2c03c8191009a030c39088150f3a1c7c411875d0e5e1c74410876b04e20ecc04d85130882057c0e285a30b3e0ba42838421088a175433386731ca63a0c75e82330b624f64714432b86560b5ca278d8182820b2c03c8191009a030c39088150f3a1c7c411875d0e5e026c289844103890cae20e809b0d660cac75d84c30ae70b6c3368671079b1a24301432b82820b2c03c8191009a030c39088150f3a1c7c411875d0e5e026c2898441038a0b6c76141c5809a057c2d18507084217543388ec282bf130c76141418322026c03c814108ca021425d848107da057c0ac9459038a4b4c25592f4838b49ec25a8ea282bf12ec2d18507010a12041f683e3003a00a493d83b3009a056499b94590512500416a80c30e4220543ce8ea302be0cac726415f809a392c210415988ca517a0a0d387028212ac2588eb28283026c0a093b72856399462b84bf1bca168c29081471ce105069c382d300f2064404d9367028205640e1815f1d4e315c25f932d1bdd057e04d819100f2070c2b9815e8387393462b84bf1bc6168c29081471ca9057e04182d3009a030c39088150eaa1c74410876b07661adc372815f01a203542d1832b18ae14841b38d8d04663a14143828b05e60bdc1e68b990caa055410581c306aa36040e24e858e4220543aa804d005206ec10485d52571363674281471bcd0cae0418721102a1d5438e88210ed60b4c0268e7d04660cac1458287004a06ec103834b06aa04dc6f6432b85a64dfc17b415f81061bcc37882850512))) (q (ReplayFast.packedGroup 6 0xe463a3800b25c2018c37994050b6e0e4470e896f1cad0e46970849105b20f0c1d9806307223a6c42fc66d28aa0c5c11b885e8e8f002c97089750e8e276e0c38e2892eb033c00582d925624b842208747030e12446e28e248e8f002c3a380b725c24bcc1dcc079009a0b440618721102a1d540a589da87230b4403c804d01861c8440a875513b64b8437985b712ea0ee41c88e7293b70b641e3834b25c2013411b82070dc206f49e8497580c625be2d38d268e8f033c00582d9078e0d2c1e192e100c601e40a9804d0de6130c26084910e8e394c7148ea9046e050449982c927f639bc0438171050a0614184896e92674f5c061474780164b8426186f30b6e130406782d90786018c2208ead1c9a38942d38237187a34945368309050a2c3413a8e648923064c0c38e2a82bf0b24370400b8016057c749430581064fbc499415f8016018c35b815f0946124418287471d5249ec62b8367287a3a1432d835517dd1d1e25a8ec28923128c0e192d51d9e12d425894151c81070e251857324f63afc2578eb282bf0644005806300f201343a3815f060a50040618721102a1e7476192df03861d1c005815f032201e40268063060a50040618721102a1e7476192df0b46141c2c481572571057e03186b3097e130c0af84911ca6181c74e47478016394c0c88079009a002c3a38e392802030c0318e4b1d86511c93d841d032201e475f89db267a0b544ba49db80b6018c49c89db01ae0b5473749db82a61bcc07980f927f638a40c2817113b5392e03186b30c0e390474e8e4a9c7315cc16d866d00b60c4c7298e6f059e070472a47478322002c0318079009a033c06a8e392802030c38e88210e261d1c7298c45072639bc9fd93b505120a140178e3d002a00940dd828b045a079c04a833f02de047274ec5e51a65392e0319447261138e606a80d30322002c03c804d0d6e12f42608eb31d7e394c75483e9059e030c39088150f3a050496884211be6026e283809a828317542ed86690d123b02005c141001638e42d18441280538e625f93fc9b0b1e6c518c8230f55050600580630282128c25384ab094a0c1496941418322002c0318079009a1bcc0a085a30b3e141c182940101861c7c411872f0eba1eac2208a311d0a070c02d927b18ae14840ab94490b724d9c07c808305aa035a518c5a30a0e110472681571bda148c72547a3810a11f2182c57305b6016c93d8dc5060a0cae1c988e48283002c25f84c3280205042208e4c828301e40c8804d01861c7c41187ab0eba1c744108713097612fc06a80cf00c611042ef8ea7146211cc237864100063a72005c06300f2013422081411bb2361474b8e491d1e064c02d927b1d221e8ca008e9b01861c7c41187ab1c720f8c005842d0baa0caa3d1c2db0cda1a243d14dd98952129499c4d8583220504220806300f201346ec940101861c8c40087d91c82016c6c28e57188a24e42c983930b4e391470e82d5269303e406b4d85a4f601e40c8804d0186018c9a494470e4620043ec871f10461eac0c8806300f236129a4c05b00f2064402680c30e4220543aa83e3001610b42ea8ec5869a0832720c6b31d62181c6998c451a7224dc32a83931a76399416a83129bb315cc16d866d0ce2016c93d86890baa0c4c7208ec50322018c03c804d059e030c38f88230f56116475c8e7508de121c1c98dd911ca03cc06b4e419c823b1622c8e588627020c142831301ad3a7e07c81b49c83002c0c88079009a0b3c06181550e3e08ec11688231d723904397875d0a264ed473a41418882018c03c804d019e035425181411d2e3a3c0c9927b09823a44a008e9b01861c7438f882110461c4c3d58e3900063a7c9fb8e609d3f0a941428dcd0516121c04c4e39a83a11bc7308487054a37320a0c4a30882018c03c804d03223a7ca0080c30e3e1c8c41188010f561f6471c927b0282511c6c2c6f30de236142c984cd08de332499e82a50939361675b8e7308de0a942438dd68283110402680631d3e128c03c81912802030c71c871f10461cbc39188010fb249ec6c284570e4220543aa80d307c60024005816707260504283842f0baa4fd20a0c1910946035406980cf02ae165c6fa8e731d8a0a242928140a65b1c7c411875d0e5e064403c92d32612144c9964d858322128c03c86e51b0a395c7278e5b0b2e311469c8507071a143409f8de2a65b1c7c41187ab0e5e064425180cb019e018c03c92d3261211bc1c98483090a121c0b28ea51bb605bc02180aa9c73035406780630d6639347588607188a34e469983930caa399469d93b5050a0c3471c822d14ed3a7e0c884a301aa033c03c84bd09823a9c72682cf01861c7438f882110461c4c397875d0f5628c423780030a263a7673282a5050a373c145809894630b3c06580cf00f2120c24284871d3a373c15280431cca4fac056488b9c8a0a946e345e39b9a0a947304141804a04e209fc0d30d6e026e07f835f027d018e03193ff0136178c4458141284a0b8c034932d0ce1050651881410136178c2cf85a300c64d843798e9f1d51222e5188141013616249a494252706194c00280791ca63a0c75492b9046649ec0c78eb30962222c9958e6ea707509404d85e328094d2651881410136178c2cf85a300c63a6c9a494251ca63a0c16193f0a6931bcc2b993611d3f14842dc4a318282) (q (ReplayFast.packedGroup 6 0xb4c74940fb80123a4c0048e530012054c03c804d01f65004060800b00c608cc3788e6f0d223b0c182808301861c74410876b126605541a581bb27d20a1c14582f288e70a1c145937285a7018ca23415383223a4a07dc0fb0016002403186b71d260e4c1af83db27d2304a07dc0c10012394c7378e93059e020c1708289050a06440dd828b0bb90306004800b1d05002600580630d6e002425180c1094e12ac2528dd925a64e1c9f8815324f6315c7488e4f01f60d5a0a9c4a7094a128c753808509020fb4a2840fb86ce37bc06cc39306aa2eaa004c00b00c61bc4004869101f601a497380050a1a1104005800901f601a4973800528520364378869100f2054c0268e4705a6030c0c9931f18ae3a1a169c04d0e3e1c8441188150f561d541698e5d01060b7c14483c725f606ec1a5822d040d0b4e93d8e8100c601e43208473099e34d207dc00b0de20024348806305a6345400480fb276e50c403c804d00c6110400586f10d220b4c31e819101861c7c41187ab0eba1cbc0a9851281f70024169800b0de21a4403180fb1a2a3a6a2c9c28b273103ee00482d300161bc434880631a2a0024a0080630882002c378869105a6164c02d80fb1cb6115c2268ecb1d4a0fac21585070a4a055c6fc40fb85a6002c37880090d22110403185d7276e50c431e819101f518f674d8e8f1cc219e493d8a7281f701e402680c30e4620043ec871f10461eac3ae872f276e032c00586f100121a44220806302a618f425f8d2701f6144a31eceb11cca19e41c98c408baf0b4c00586f100121a4422080630b2612fc1dc80630882002400586f10d220b4c2c9927b280203540678079009a175c74d8e491d2219e41198d3526e6190414582851cc1175e031800900161bc434880d5019e175c144828503760a2c2ee8d151cb5177603c804d01861c8440a875500c608cc96e93e7040d175e03c804d01861c7c41187ab0eba1cbc00586f100121a44220806302a63454289d2d31cee4efc2898c41099e11ba2c9cd151d610b4e00586f100121a4422080631cf239f474585d70bba164c743830505a5164e2d185290a423632169c19100f2013416980c30e4a1f6c401872310021f64031859309a6197a2eec00b01064cdc723827105a606440318079009a035414492fb037608b40aa83059a72195469d40098882002c00482e7078e0c146c0835d12e90c1600583050bba4fc49b482c30c7e39322eec2e7078e0d2c03c804d098613047268ead04660b0c0c9932b01862c3c73243059cfa130431f8ebd27e20c1472e40098882002c0318009276e36042608746801311046c38e39001206440c783b91d1e4c9c6f440098882361c71c800b00c601e402680091d1e392493d863f04660b0c7488e610186070438f8ea3104619c4333872f0f560334064867326e60a2c148828d1b9a38dc02080ad0152120c0b7847304ea0592004c063288e002c37880090d2a01e402684411b0e0b140618721102a1d5471c85dd1cca016c2f8844d085a0fac73145dd85c218fc33885d50c79002603c804d0882361c16280c30e3e208c3d5872f1c72002c03186671c960e4c0b38c410012001c2678ea308de1772725c4411b0e38e433385d50cda0b8403c804d01861c8440a8755001618f42f88e4188b239d271cc00b00c601e402680cf01aa130c26083b91c9a3a3c167823301861c743908821102a1dac3aa8e390baa19a4339937305f60a2c9f4828506961b847324e399c9a01343fe863c9b0f002c0318e7d098218fc2eb4d158cf234ea539ce910c8234d22ebd3b91889143633c824914e50366a0080d925cd0c161648e468017002c02c93b705ae0c14251850d1a2a50e4a2692d51b0e3a6c25885d69b0f4b540318d2707263aa44728dc49a2b143425184ad0966175e75f8eb31d56167a286c4a3094e12ac2528dd925a6167c75e8eab1d4d0c1618285d70a192c362608ea893b714c468a459789863afa286c3051d26018ca2383052812002a182c00b05ae14341828191031e508c97083b91bd2168c29493fc860b0c1400582d713b50c16286800b05ae016403184410b2e2c346c38e9b1d2e3a3c93d8dc5060a3a426c3c2d7276e01640318d270b46167c7428eab1b0e0e4c61f88e50c8237147534d879cca14a429092ca9a4f3ab47398ecf24f60e4c9fc8eb6961b3af49be8eac8b2f01e4026850d00160b5c220943b01864edc0318d27161a165a693c50d1d5e002a586c50d00160b5c02c8063161a03e449c80d6961b1c8c40087d900164edc0318c450b260e4c2d38e1e94db121c480450d80160b5c28689dba5c20f1c1ae941892eb13040a28dec90bf0fa4a0e450d888214340c883b9097e3a3a286c44100164edc42f80630a1a165e7308e8f1d3649eca25450d80164edc42f943100f20134061872310021f6438f88230e5e11040658063265a03eca238e73097e399207dd3b700b201e43728597188a34e42c9850707260e342d285a7267a361c2868e1f1bca04e40da80fb26f5217e00593b700c6130422087479d1e511c73243b98322064c74b43918de6066c2d385b71a4d070e71182cb1c3d002e35b800b05b20f1c1b1839109460ee43a3857318ae070a3a3c0b725aa12d49bc43b98946129ca028dd887230e44729839100164b844ed800b00c61d1c42f83b9016d217e16c885f0785) (ReplayFast.packedGroup 6 0xb8c1e3835d001205146ee40e381821adc32d80e325ca29c44bac3632795038e07280e3018200249c08dfa8cb7030435b865b057e0f1c4ba92e506c525d606080091bfe0b0c9d48e048cb74e1432d46d7a5ca0bc4060465b8bc200247028e0f1bfe196c2528e108cb708cc0048e0f00fa030402680c326561c842ee8e03102a0b9c3aa9371078d178606080090d6e0b6497083c706c64b949c940c180120304936430589863602073c4a3095a3af474740c181820024073927b060a4edc32f863f0bc249ec04284650012013437886b50cb64b4c9598e0b267a0394972816d00f6009c240847f094612ec24180c31d521a4499c85310e3a19e468a88211a421edc2c584d88cb702144c189748c7f12f46c045e180c612ec2d192f5161a0fb497285231d42382a182c0e724f60214004830501ce49ec04286b70d6a25d4972816d06ce009c2408441097637cc7298ebf0a620d54239c51117cd0d4e93d8009097a4bd401383ed2576382421d8e0a81cf039c31f835301ce0304a00938508e5165625893e288e7002470c85dd1c0a383c7058dff00fa12c4239819500c6315c6ee4473846603940418009274a0134061871d0e421c8c410881510021dac3aa87d90b2a37741aa8933040e19540dd84728b2b08cc07280830012165401282870516178417b45958012315c70a805b0272141c29285950aa6384a1a9c0e706a618fe9db93850bb915b632d8df88a1b3a0472e86411d150d4e06080e7270a1074359860700121bc470c8e051bfe17943488e110cf235ca073c0c10a1a3604073850d01824e144f280091c1e382c6ff83530b4614a42908ddd028e384a1a9c0091c1618fc70181c1274a190c03e8e05046603946c1804d0dca018c70a8a8f02aa030c75187210cce2054339875526e61b8414782750dae0d4c622856d101d2c3600486b5032a062c0318ddf0b46167c539c5b10a5d29c607180e5166a4d2a4bac0090882384232fd3df2816397223ec4c1028338442208e0a8183002493681410de61bc4060865f276e4e142ee808508fa120471894108cbf030400480e70cbe021493d84811c16009c0b6465f81ce0504a0080c1270a00249d2804d1c1638646ff8e0f0bba016c03e84b101064ed415282d5050a0c4c6e28dfd1b7a035c03181bd045a036c18581550caa2a5a073c441270a039a2eec0092841039e0048e108183002406080cf0bb9030606781410012110406080630cbe4edc9ed80e68cbf002422080c100c60504a00865e8183035406980cf00124e942ef8dc5097603043208ea68cbf033c073c98301ce128c06a80cf00124e940268e0b1c3249ec98a8e0f276a0a94142807d1bfa36f414580c30062121c9b580988cb719046f2463d9cee179472241418cbe002432d897502820b6c00489db088218f42b98a7100b637146ec463d801218f2538c2db12ea19b434486710baa05040bd8009009a1adc2b9805b1b8a0c4c948806306ae0d9c9728dff1c2e0b3c11d940693b71bcc378808100fe02146de849d14da383a4bac14100121ad426184c112ea1104708859725ca276c6f94975801213040678304921f0b3c72247478d12385a0a0c1410cbf002493641418012050432dd3851c21050628680090882050431ecebd270a382a0a0c50d00124e9437986f10ae649ec0a0808100fe383c24e81c588d2243a0a0c17b0a1a15cc93d805b08820b6c336868902820b2c03d8009009a071406b80631bb203e4061871d10421edc31e84591d7118f6344867302f6194c00493a508d2494c22c8ecd0b4e38b20bdc00901c6036c0738e291ba605ec708450d80121304067850d088217764c18e108a1b0024182c9831c1505661aa9412828305049db8009270a380a0a0c2db028215cc338866d00b617c41898e411cdd050628682db0012033c25e84c309820c14060815900c60b3c0a0450d81b6039c9fd414180fa128c16d8009009a030c39088150f3a1104708859702824b949688df28183002470580c11cc90c160048dff018239120acc0091c1e39b4060d34d02d9018e0ca81991bea4b9470a400b9c923a6c35986071d1e1794696400980c2018c00580c102b2002405b8069000a0b4c182865a82a70134a33400980160024060815902a6128c173866d0ce202fc03180790de23a0c6c086951ca618b41199271145a09d4538415382a63a0a0acc06302b2511c28645d787a6304a286c0c10a1a00249d08e9b24f64dba289d3a707b60d5a286c1590182128c004800b00c61adc7498d810726394c2868ea924f63acc25792b926f20d541b38baa8a1b030400484ad09663acc75a8ebe86af4fa4647415982b203040048ec3096a12c4754927b1d650b4e9618e8a82b3030400580fb1cc2056499e8465095e0d5c739415982b232b207dc4a328b218fc73d40c18016018c06080fb05a600141248a76860b08cc53b41539cde0b7c0a942d381f60304004800b05ce0f1c16982c1060a0d2c03c8e5306ba36046f98b0d0b2e03f40c79412860b030416982c101f60b9c1e3834b07860f240048079009a08cc37087590ea21f6c41087250ed6030c17d81930ce6165c33642d381f60b9c060800902a70f1c1a583c3079201347378083266e02e41448e53051606ec11982c3261903ee0048e9305a6030400580fb276e018c73083db079e323a07dc00901f6))))) (q (q (q (ReplayFast.packedGroup 6 0x63c1dc8e911c92398474d8de918ae19043038e8f001617940ae8c5480c702cc703819500c6026c6ee40b38322063c1dc8de90137315c1a9408981824c9400486b701360d9c059846701b2196c0448da51d22392474d8de901ee19041a880fd00a200246d2841d00b62faca1a84bf0b4600e428381330e5620043ab86e10283089c03640898d6e0d9c1c980891c9e37bc1aa8bb681131adc1b380c1083a0e4c0a080f701120d342f0456d8ae251041aa8e5681130e4c45988b517562ecc23585710ada190423680fd1cb63b3c2ef81c10b46141c0ab81330e561ca440088150e0a1d84398800d04f605840168089051605bc0548dda8cb7036405986b701360d9c35986070cb63a447248e8f1d3637a42f286412461196e05986b30c0e036423386b701360d9c1c9865b1c9e37bc75d82f506aa2ec232dc0d90166119c1c986b701360d9c0a0863f81ee18f602a8d2e8bc30d3c6f1415984c601b20a0c0091b3e365ca0d8db881b302cc23386b701360d9c0608e611cda39146f28e7706aa12c406c841d028212fc2d1850702ae12fc2d185210b3e00246d080f700aa1bcc35986f11cde16e40708dc9006e056424b92b708e701b4131860082b300dc03f80f702fa02aa0a0d43317dd03663598e650c0e18f460040b38d6e026c1b380090de61bc416d80b30426381c7078d991bfe3774708805501ee0d5406c84c101ae01fc0a089da81b337fc6ee83550d6a0d4c705853108e63852059c2db0d6e026c1b386f30de202cc0ac805b083a130433885f101b237142d1807f0a4212742f08e931d32115474a45e1872622d447288ef11c211a460140d985b61adc1b386f30de2036407b80d700fe12742f08e91286a3a4c5368dcc8bc30e4c45a88e511de2384a20846906aa393a0acc6b706ce030499286b506a614c406c81591d2239247478e971bd214442b8835117c1056635a83530a6215cc1c981590c7e51042f08e4f1d4e3adc1aa8511175118fe5d58c3902620d346f145e18de61bc4a2085711cae0d545d98469174a120424e415989464d6c37985b7188a51042f080fd1c9e3a9c75b847d02b1178625185712882395c715859701fa0d540758bad01861c7c411872f0342058206cc6b706ce00246cf8d971b4a48e406c40b385b61adc1b380090de61bc46d08e611cda39146f2805501ee0d5405984c101ae01fc46888c10283127423488b88167379435a83531cca14c473985110ae22f8204dc141013602cc23345dd9d2e388c37985b71d26038e2d38d248167038c0594467a83e084a195c34d1cb505ee1af8136816700243598d9f1b4a36bc6dc83930c8230fc91c8c570c0e119c6d5409b8282015c00482db016603e404d857301ae315c008832b02f63662195c0f926a105ee00492390656369204dc0b301f2002404d93031b31026e26180b301f200240bd809b260636d20bdc0f900124c0c6d7409b89824d6c25180b301f20504060932502f6208c38f87d701864c0c2b884a300ae002435b8db109aa026c2c8417b8ae2130425187ab02f606947498e8f07d211bc2438dcd090300dc92741a58ae2511a0bdc5710012511c6d240b385b6015c06080090de61bc40bd82131c1e36647088dfb01ee03ac059857301ae315c03f89db0b6e385424e84690b4e240a0bdc2db02820304992817b0ae619c462b85d50be2069472b8eb71c563afc76680510382129411c80eb02a906963798c570b6e107416d80570012069491c94350ae203dc1c98eb31c4e23a406b41a58de6315c2db82db00ae002462283931b4a3a4c71180f70b4e24bc06b417b8282030426180b302f611f40d28e2b01d6165a23eceb301d6389a0d2c3930de616dc2b88c3d034a1354714417b9d2603ac711416d8012366c0758db0828300246d080e381ee4c0a060c0c105960b2472440c1921e3982059c4c126b6130c2519325018602cc1ee80e301824e6c70340c1894613049ad80c30e4220543aa84c30012030411381411b4a392474782630ffa176c74c414186960d5c6018571069a395a060c4a309824d6c061871f10461d7439784c301960b6c192831d0d120a2c0608393027f3a4c747843f1d31038e25184c126b6030c39088150eaa032c06782db01c637fc70588950382083411385db0e8e0c92071c4a309824d6c0618721102a1d5438f88230eba1cbc26186b706be038c11386e11c92393c72b857106ad038e260935b0986032c16d8325063a1a2414580c1072639247478e990382176c10640c184f6001c0e081671c9e15c472b40bda71e19a2059c72310021f642518e6d1c0639bc7398e1f0ae2169c2c88507027d002606080e300120b8c1e3835d01664b849c28de0816702cc004817b018102ce9c280c100120b8c1e3835d276e038c6f0932f0bba4b841824009818202cc042800925ca05b4013848101aa0bc2004c009016649ec0a040b3a70a178407180b3017a0304004804d1bfe3814119847d010602e416f828905160f0c1e381bb261d11f600480e3016602f406085dd1c060b9c1e183c707920d2c0a9867308fa19b21a9c4c30ae505ee31f806881c74e14060817b0cb6038c042835302da009c24080d50dad0d4e07185e124f60304004804d0d6637fc7058e0504660b0c1a980b7000a181c25a85e5280e219c99540e381c6051406082e3078e0d7400487be8cb7) (q (ReplayFast.packedGroup 6 0xa1414481c9057a15b4078801b051627940c8807901f6035c26184c126b60bd428985710b2e4c742f0c0ed079e4b722b6c06b05c2020c14481c9050a0a2c00589e5032201e42b68e4f1d0238ec713805104520f4c07480fb25b915b6005806b0de2020c17082850512072415e81bb00360a2c4f2819100f2002407d856d0986035c07787311b4515b61ef89e5032201e4379872b0e6203bc06b84c10b6e4d6c2f08e531c3a15b472b45e180f206444f285e10e4220543aa871d10421dac76285d50cd219cc3088e2b1c7e03a411493d88e6300246cf8d9b1bee1dc402883d325b91cae3798e211d0e15c42db896f1d051ca670e940d1b8d1c16316806c8e03002c1ef857280d7002c35b806b1d0239b41c9835f07b6300c1e78ba28dff00249268dae8dfb39b474086f128ad1b5e0d489c513821d1423592f88baf1c8c06142f58c223a1a06cc6f30de20ae40c280d907260bd42eb85711c5650346eb45d798262b241e982911b850bd67108dcb1d0e05c42b889b281b339746e48e1f1ce605c41e98571138103060048da11b46366c91c83930bad01ae00582f500d639141c980c10902391c7228e530de61bc415c849d1b8e121c1488ac280d7002c17a80c101b2120403545e3894a1bfa035c4c30b46141c2cf85b10b12279437986f1057212742f1839300d63a0c6e9829115a22b242348ac280d712940358dcb1baa03b40ab8dbb087a4dda035c39301ea01542438ac305220a540358e348bc7279472e8dc91cde39c406f84a5109210f473240d980a227940c880d90bc60e4c0e086111d7e129403c8e8701da030c38f88230eba09ec32dc28b25ad178e3088e7281b31bcc37882b9093a03641c9865b0bc63a0c75f82910ae22b2232dcdd70c2315c428945e3890e2b0c61282910ae23a1a06ccdc91ce639bc2b880d88183002c17a8055126203020b2c0ef00a2064403c8573072607042f0871f10461cbc3ae827b05164d645c1816f02ca058407e94408bc3177c7418e291d7e03a49e645df894a030c07680eb1c4115ce37985b71cba387c7398e6f0adb0f4c2b885a71911030600583df0de61adc378849d030a0304261800d8b3e168c2dc852306ce0032060c6f105721bcc2db856d072603042b889b3184a30f46098ac90126068c6e1456d8de616dc72e8dc91c3e39cc737848707a6169c63442f593ca064403c80091b3e36c46d08da300a203b425283930382030c38f8723104620043ae878f04f60a2c1488d9325ae0e4c0c880090de6366c04d83d30986167c2d193e50b720d542918d9685533a4c74886f30de2373424e8185090e05c44e7417b802a01b20aec6f10d1a3b0c6ed8ed3090e1842059c6412791003637986f1093a06140ae8393001a05ec1aa8e531c3a02cc6e3417b9bbe37cc0598dba82bb39bc70f8e451b923794243817106aa269a060cdd71c563afc059c171090e26ba04dc6f30b6e002491c8db51b62366c031c5a7187900365d98bab08d22e92005c0090de61bc40058083054a0b5414480150036018c0068e0f1b3237fc70c8dbd08e60bd4708849d1c2e121c2ec8ce0801b018c005808305aa0a2400d80090de2026c6d28e9b001a10746e28473286a3a4c3468e990cea34ea006c00b04e2026c2f193b51c6e00cc724805100c64e8474880792802020c16a828903763a3c1f480b31bd203f40c7800d0dfa208c38f80c301c23a4a04dc07900c6002c04182d50512006c00a828505160a949da82710d6e1bc40c880c1083a371404d80b306ce0bd4239868d02ba3ae47278ebb1d6619d42ec8d7282bb1bc434686f3093a05740bd82a90ada0d5469d8e530cea3962154c2a9180e1954604417b9cb60d540bd447381ee006c00a815885eb03dc359847282f73b0c9ee943f090e2f2a04dc0091b5e00246dc84b11b3e014404d40c180c6500400582a50de61adc35986f126c6181c05983670182162424e817b1b1e393c6f78ebb05ea3acc6e8835517d22ff45d88bcf01c20e340ab84e1246505ee37886f3054a127404182d5050a0a2c14486b30c0e4d6c0dd827102f615cc2f086f10de612741aa8df31b7637b424385e519c115ce15282710552177c44585731ca50aa61548be88bbf17947548dcf0ae7121c5eb42a997fa11a45e7417b80f237e476193dd27c23ac407e817a8183002c04182d50512006c9da82a5050a0a2c03180790322030407b84c501ad03069b1935b018102ce005808305aa02cc14440638016020c16a8289054a1bcc35b86f10d6a127415484c30982018c70a8e0b1c0e383c6ff8e111b7a02cc24383671bba14c41aa85111791018e00582a90982130c37886f3054a127404182d5051209c435a80631d223a4c2f18e971d1e02cc24385711bd214c4189c51119810aa604182d50512006c189866c80c701e4031800b01060b54142828b05120a949da935b06a639ec06080b30ae6393c6f78ea71d66374475b82cf06aa03f428880e1055115ce1a986b706ce15cc065935b00f20a9404182d5051206ec00d8015050a0a2c9da815d01fa177c2b8931106ad177e75f8ead1c7e375c0bdc3e90066121c0708099001a1c0438b415d8de21bcc24e94411be636ec06cc48719910306004809b1b5d02ce012801b0d6e05ea04dc0091b3e36c46ce8d93059e00cc24380e101134ef404c400b8d66022403184670322) (ReplayFast.packedGroup 6 0x9ec17e431d809e014c9bf42fd81ee095c16b871f0e46208c400875d0f1e4ecc1c293ce84f74edc73680091b5e01640dd81bf043e38ec01d870482b304fc005827b02b20bf4a21889685fb03dc12b93b700b2387c06e92ef1b91056600593b7264a003409f827b01ee0644a1880590de20bf41c9829d0d1a0c741dc84bf02b217d400b842c87734d8c061805311da1904758431d872603dc12b82d700b21c7c391882310021d743c78385063a0a2c13f93b3037606fc10f8705007619047214385872603dc12b819105ae01641e4831127ca509c1a58705002a4ca217ec257276e0b5c02c86f11cde0bf4732829d0d1a11cc2fa821e85fb03dc12b93b700b210d41dc429d81ee095c16b83dd064909ee9db80091b72510c6d0413f801a002c16b84c3013619b4344813f00160b5c00684c30cda1a2404d827b1d663a9c21f8eb884f7002c16b800d098619b4344809b0ca64edc992827b04ae03dc1ee831d05fa0e4c289829d070a164c714438581ee095c02c92ef07090a761c982cb05160bd40c880c30e3e208c397875d04fe4ecc0038001037e059c23480890ade0a742c9ce25087e38b22b7ce3d055a374a289c4c31072504214ec39305960bd40c88673053a030c38e871f1042208c3db872f0eba09fc9d9800702ce058423481a324a50bf69db82fd1cdd0ee69608e6287230e1471480e11b850e1607580dd1ba50bd62568d90853b0b2c07b825703220164061872310021e3c9f2834b02f64ca213dc0091b6236ac0e1c43f1b6d00360068e911d2e15c474b8e2307223a4a006c00b276e00347138e6d07260f741e88c20801b002c9db800d07ba070c7158e7307260f4417a41c38ae2511c70f83d1191d00361dc800b05ae4edc99286ad001a03dc04d80fb04f6070c12b83dd063a0c9414586890dbe0f2c14e80eb1c3e38ac1c985711886304c1c28a2c879738a475f8e6f0ae20e4c1e88c12853b030c38f88230eba1cbc14e8ecd087e3ab214ec571053a0bf6732843f1ce90a761c993b3000e059a0e1c2cb038639cc7378571072109ee16b84a3095a50da07dc6f30b6e014c7328ead1d5238941c985a711cd026e2608ebc80c738cc71f8e1b072615c4031400d801236841c9809a801700346ff800b1c0e381435b83db0dad01ae041922e801b00340358009268e3692035c00d1c92002c73c82c300a23a4403c8e23030e03a40358e9b2742030c38e88210ed60f5411882fd05f501ae73c8e2301d2061c1ef8e490586014403c83d5046203ec74b8e931cf2388c07485df0e3a1c8441088150ed61e7403582fa81f701e4257857125ba23d46098c8d051609d49178e6080d7129426186730cf6199c74c85d50be2168c747850726a50036004800d00d64d1c6d7406b80d6002c378800d0d221adc1ed827b01f60a741af83cf196219e42f18e52853b09c41ed86f10de61adc3728e471b120d7c289834d178a2e641e584690dde20b4405876717ae1274043829d176e15bc55f40fb801601ac00683db04f61adc07d835f0166184472240b3872602ca195ce6f1ba60e4c14883cf158109ee4f2819100f23a2c72d8ec300a2129407680c30e3e1c8441188150eba1d5413d808306560f3c11892d90b26081a13dc0791cee4efc0e0827b05160a4496b8dda8dfb00246d08db1072619046b746d786be18461e785e3869a2f122f0c29901be4b722cbc6551a6515be1ab815b1356029c5eb450f8a1a4ee49e442f59826306c2b882d38c823b3a006c00b07be00240068daf1d02389c1e993951c4e1bcc6e8818505e9055e37e803701de1bfa006c00b07be01ac00682d30a1e15bc0ab83cf1c3a1adc2cb8c5706ce377c1aa8bc48b2f38bc70e86b30c0e38942f28ca682af27940048157272a367a0abc597272a064403c80e900a212c40618721102a1e741e980090bc2168c28381571b2e315c9aa8daa8bc3020c00480d5050a0a2c99a459780124e546dc456f8b1227940c880790de606140b280d50b3e168c2d285070ade387471793d51b86014406f80c302ae1c846ef881518ae1e749aa8e248adf064403c83d301d215bc6e3817110861b5a2b7c19100f2014436b81711bb612c40ab80c31b761c849bb881507d217943ce84208a1f002c1ef856f272a00246cd92390a1d15be1ef86f3030a15bc3088e2a8adf0f4c30882f51bad0b4e4f280091b46391c71082d31d161844743939500a2064403c8dcb01ba030c39088150f3a059406a85a30a0e055c6f38c5726ad059604186f125fa0a12006c00b07be01ac4f2819100f21bc417480fb02ca069402a800d00fe03bc06b84bf0d224d6c1e683930ade178c38f88230eba165c0e094431cb5165e077803704f60a0414686411c8638bc1e9923f183a15b633d8ed2879b39dc70f8e6f07a619e4658400d801601ac1ef80fb0de61bc415c8185079a1ca4005806b07be03ec3798185079a059435b800d038201441c989e5032201e425f856d10461c7c2ef856f8ade3aa22b6c39300f21d74a21827b0522376a1e6ce1f1b920f4c17ac171139506960048db91b42366c32083930799059600583df0e02036406089e502ca069472b40fb8a1a4ee462f406b801627940c880790de201ac04182e1050a0a24145801b03920af42b680f101f6035c17a84c11c9e3a0471d8eb326b608a42f042f58de2002c035808305c2))) (q (ReplayFast.packedGroup 6 0x1d5402882c500de038e11886e081bb01ec03f828104fe06fc1458b2b2205036602d843280c7018c06c806f01ba3d3c0a2903e81bb026c06e8f6f028a416206ec3cf017a413c0a28f60817b0b3c028819127ca02f4370409b8462026a06ccf7f028a4192060c3cf22e102f63aa88150f19026e11b8f6e80df0d341a7903e80c73c3c0a29018801b002c35b800d25ca25d2006c00b05b20f1c00582d925620f0c00680f700c6020c05c9331061205ea031c00d00164b84379806f030a018c1098d3918be056c4f4406f8d6e2e0c1b1406380161adc1b192e10de61acc378818500c6315c1a98607016e119c3208e451c3e372473281710bca275c234849d1399018e379800b25c2003407b82d907864ac437880631bf638547018dbd093a38442db85a7090e309c13a8af106124cfa031c00b25c2003407b82d907864ac403780cf00c6387c32092e70cda0c5c99f40638de6061407b80630ae2211c47281711b924cfc13a83091119018e0678e7300c6026c6eb406f80164b84248800d01ee4ac416c807d01ae128c0378e1d1c56387c6e18051059215c432092e709820e447148e250186121c1f4872708de02ce3c987ae80df002c00682d907864ac41a586b300de02cc18b8263017a180405b85971a7502ce00592b1275a0032037c2d901ee035c25192e109220f0c03e857108d2395c7398dd700a20b240b880dd26da37ac0168140801b002c16c83c325c200243798d991b36367c00693b5054a02e46ce81851b260c24115817112f100360048d9f00a2366400592e11b36061c16c83c325620d2c03e8da1059201bc059807f01e6003406b80b7094603046e2816d1b56030c4a693168183002c00492e1247200246da8d9b0de636c42db80e28167002c97080091b36366437986f1030a364c0b88db1093a121c4e7406f801236846cc8d9b030e1bcc037864100fe033c6dc81851b26026e33681710622210441d406f8012367c6d082c90c8200346dc400ba70a002a031c2d31ce5003603e805100120b6c6d8816d094a030c39088150eaa003410681bb03820a246d0400d85b600242ea86690ce21a242608db70bb636aa005c0090de2002c9db800d1c0e383c6cc8e0308ce026c70584ad00c6381403780b304a60f6c6fe82b7079e0a3457640b3801203646cc406f9c0a026c70580531c0e4edc70182cb001236649928dfb031603a41e9806f044e094c9cb92dc80df4edc7038dfb0316380c1658e0501d20f4c1ef80091b324b24702809b1c16014c17293b71c064c943788dfd056e0a344fa92e9048217cc70b4063801a002c9db84670136382c0598e11087e385a006c00b276e002435686b70de200340608da51d2239840378e7901ce096c12986df07b638dc15b8349051a03ec2b88e9702b23a6c320806281f72a8c588837b15bd039e060800b001a00246d280d980b24d12037c00900de3692060c00b276e1ab435b86f10182039c1c9813f01f6096c12986df07b60adc1a4815701b21a540ac815d0d5a1b7c1e78c1f07022cfa0aece890a1a3a2c741867518b90566172938882af3a040ac8e3a81b31adc35683490726055c06c8e3f02b30f3c1468ac082af3a1c06cc57101b104fe006800b00b24d1407dc0e70726030400593b70012368c07d83db027e0f3c609413f80120c1491c40fb8012368c6d786f11b721a4437e40e780164edc060865f0322003499280090de2368472e8e6d01ce089c12983db056e0f3c2408dc90df6037c5988adf110211ac96e40e780164edc00680091b4200e400493b71b4203d499940c18016003406080e700de00246d794431b71039e00593b700123684006806f807201ba060c00b001a0304073803700dd039e12b80b301f20b5c9db80590de2039c15d832100de0054008821f2756035a073c25700b2080206ccc1318860dec5a240c1813600246d58db1038602ce16b85f3278901be12b80f92665018e74d93b71cc239e40048da50de2096c129868f1d3238dc15b8677051a2cb2006c0631d22002c9db8e61264a00340378e9b0c82388c73c83df0de21a44749867907aa32a2037c0e71c46061c73c80e9276e197c04d8e8f00a6030c39188010fb239846c586f30dca3a4c6c084c30b6e3a5c2b885a70bba30f42c88643071e0e542854063801a0f7c00593b70012018c6d781571c4d01b60e381fa80c7018c005800d07be030402c80390b2a4d9400593b7001a0f7c03180d907261bcc378849d00da238c476846911bd01b6378800b276e00341ef80c100de094c15b86ad04b61b7c113806301b20e4c0c8865f264a03ec03682170a1e02cc2b6832a81f71bc4379849d282e0572037c00b001a0f7c060803900b201ba06cc6f10d220f3472e406d80da036471080df1b85036607480dd1b9501b6061871d10421c4c0368e211c6a372c0b88033052a0252036c6fb26e5018e00582e5001a0f7c06093b70cbe4c9402c86f11b02032c26180d90ae61cac01b80630cd21a5412d806c80c71bcc2db93b7013603ec17a819100b201b4113821704a60d5c1e580630ae203b4146933b25b903069db80091b46030418281a4801b0034748800b276e398409f8e9b0c8200246d280f704ae388c02c92ef055100360068159063a00246d780f70016095c09f8ebb276e39b40c8943105ae4c94378829d1d6611f434684ab0186) (q (ReplayFast.packedGroup 6 0x1ec3a28001034909fe01981bf037702549d1827c82f701ec14681bf034905669a381419e9e053c0a29163207e03fc0a0813881cf09247a740dd87e20fbc35f40c185661be2031c19309524d7a003c06306960374003919f215245c41658393032207040738280800f056406e8063069603040bd9179219a0d94003814b1ec1001e7f590cd07a6429c0b881bb221e037c0c880791cce39ac13f84cb02e20f4c11880df058600040038791071a064403c820b0e821d4c3ab930b0e2a4c14294876b012e058c0d4873b0b1a13440a6929e899717540a69191250246542ec85db232e462426084ca84ff08c41e982c300a2081c3ab92bd261614a45fb876b035209fc39d41bb858608a406f803305321d12060c0dd0462018c06e817b214e05647f580df22f2064403c82c300a20d2c3a480c103764af49858bf70ed60bec264918e837745e47f58f61018200bc06f82c30696081c0dd81bd221e196c3a2828b008a0d7c1a381fe8cb705bc32d474981ea1d24887874b807649323a4c0df058600cc0de8299040e1d4c98587150ed60254179816f0792496a0bdc0dd05860564031834b038205ec7ec82910e9209f20bdc1c1058605ec3a4c75f155608c410343bb9556057a0bdc28104fa0e4c1488ff882b303749ca817b233e0564854417ba72a0eec7b0817b1cd2002c09f44cb8a4a0f3209fc03f027d0eee06e939500c6132c1dd8f7f029643721ddc1c105860d2c1dd82331e4a3c3c1e98393098e1d1e14089530f150eee0e082c30696057c3a9875712a64f4c1408393213a0f4c0c583ba8cb7119c1af44cb8696026c0e082c302be1d4c4a9865b04f909fe265918e81bb018c1a590a3229a44f48a08393059603747f3829104fe1d849e983cf098d03768a6913d00c60d2c9ca8f4f01ba052c86440dda14606441c9817d01e20b2c0d980dd07920ede3b093d3076d069616081a48e8b01dc9a145e180ee1782044c0770111055602881548e830144499473f80b6499a0a9c2c302a51cee16293d88e6b01f442f4731895e4b42397c60924e91cae2c2927e8e530114939472780ee27aa392c00924711c8e06492448e43115c93446498dce1922323c6e70c8d191637386448aeb1ba42ba45cf8d86173a2e8c6c30ba1081e0288206813301dc04c427d80f609f20b1c07902c5059e03c8166812b01dc04a447180fa11c2210c05308410836028820c84130144104420b80a2082a099c04f026511be03e846e812f01dc04b43458d8e0d1227bc6c509ed13d636284f489e71b14279428180f60a0223ac07d08e90e5e3758396873b1bac1ce439b8dd60e6a1ccc6eb073113c636284f084ff01ec13f45d38d86174a2e5c6c30b95173636185cc8e3f206c3e4471d90361fa2389c8290f611c16414873a8e0320543c046ff902a1d2a37ec821281d1bee3ca87888ddf1e543bd46e18f2a1da236fc7950e811b5e3f187e08d5b1f8c3e546ab8fc61f12330c7e30f69197e3f187a88c871f8c39f461190161fea2f1c80b0f65177e40587a68bbb202c3f5459790661fd22cac8330fe1164e3c987ba8aef1e4c3cb45738fb6200a2b7c8010fb115b640087828a5320043a2451390461d22287c8310ddd143641786ee8a1720b4377450590261aaa263c39303220b2c1db415f80a2057a248c0ef006e4c1a23fc059265111f6374857688f7020c945447381064a0a233c04524f902c603f80b0815b01fc056421d80b20872219c08508f510c6042847e844b0164112422180b2088210fc059043d088e02c82228513020c144428381060a0a142c08305090a1e0418286885b016c216413d80ae04f2038c05500e102ae03f80aa815301fc05440af80fe02ba09dc057027504e602b8138885f1b2c282442b8d921b7a0b5c08102d50f7e02d842e879b016c21843cb80b610aa006c46500190ef62538dd887730024330439587e6497a1c8c05924450e3e0048db8870b00246da4357801236ca1a9c0091b610d260048dae865700246d5431d801236a2182c0091b450bf60048da085eb00246cf42d380123672154c0091b350a960048d96853b00246c9427b80123662109c0091b4908060048db6838700246bf413f82fa04fa0d2c75b04f905668b8807907260b3c0e0815882f7052c86641618a4a4624220918e82b30a043af881502b105760a5909c82b31d54028834d01361b820abc199217614a429190b3088a42e20a0c52522b611048b0413f81e201fc05580a9245606d209bc057026d018e444806281c7193c15b40bd869a02f2061c291051a3f72031c063018645348cf90ad22f24194071814321b9038e0e080790586014409f8ff9052209f43af88150eaa0d44071413f83820b0c028835104621b843aa88150ebe196c13e40c3818642a48a0917120b201e40c88393059e07041aa828101cf1d74411878b0779030e1629395027e039c853904f1fd601e40c883550186443c07d8143219903ee01d924e8187037c02881bd04520a6401982070eb21d443ed88210e4a1c6c3b580c301320bdc263918e81cf0b1403d81c101f6039c80c40fb838201ec02882c506aa05041aa81c100f60144162839301f60a020a0cfd9052209f407dc0fb0ebd04fe162913d214640fc7f3807b03220e4c07e829104fe1d8c3ed873502c205c49a390c881f720543aa80e281cf0e4c140875f102a) (ReplayFast.packedGroup 6 0x16fc2e847e98806101c48241598c8205623a4c749201e12c480340638c82018a3f1c57108dd1f8622b844d20ed1d2625287488fb7011409147d98bfa08923ebc08305be035a086c10d25751f2e024802a8597170c35f420d859607041aa93f304191f2616081bf051a09f23e2d34105ed1efe33c82fa8f7714843dbc4bf07991e5625c87948f6b0ac4193c0f301590c7e19380c9063d1ece1ee817f0df11ec61d38b4c8f5f2d341d68ad68f5726c41d58c0e8f530d3c82147a78b7a173229ac4dd0a6a13ca3cfc5950fc91e763f385cc8f2f15ec37c41258af610ba090c12500260482382c7050fb91e561f9842c8f271c743fc441b83b649e2209c413002e106a3c8c50b0e1a1a0a3c7c6ab0a191e363c287e70b961a94278478b8d9a1be23c3c7c10f0d1e260d783dc8f071f042794781862e0f823bdc2df07851dc636f850e8ed307c43a94767834e16b23b1c597254106b60d680d68ec3150c36e475d86220f8239cc6590e711d5e18886908cb7072414141bb86120f6a037c1bb00de0d448a645f780fe03c406b45298b0a4a3406b807f03090eee02180aa85031e8c97a83ed249106660cc818f050106660cc9017032e42ba0ccc1950322066480d4281832606448354133809e1444398879f026509fe01b80aa837701bc83241618c9e127a0aec10d02d5056616481c10375018e14681bf02b1000600080630c7e3d840a781452322413c07f816102710506023865a80c7018c030827f00c6000431f8f2501d63e92031c28100c60574031828102820b2411b814b0a51055e2fb86be80c70a040a0800100c642dc0ab83bb275e42b21ddc15701f20b24028807b037208dc0a7834d02be42e495e85b1217612a40cc8bf682af0b24028807b07ae42b411b814f028a0d3485c901902be03fc95e93c1027242ec0ab84a917ed018e000814105024b8403140e78b8e1afa031c0f901ce0b24028807b03720eec8ea8237029e05148eb90650b62018c44443bb846e0eea073c2c90382014403d80e723aa08dc0a7814523ae419407f88892782018e1a591d900c6057a3a3c0f925ae05f401f82b1055a02ac06185d78b024aa2140c14104fe1d7478782811e4915be2c186f88503061c16481c100a201ec7d2814d02863e9c77c80ff278204dc09c8fa90696141c25485a727762fdc37e85d712a64af43a1856f0502057c2c8838302b606a21ddc2c9077509fe0008141059207049a38f0f0e8e4ebc16481c11efe1d5c1c98191069a0e0c13f474787ae3dfc073c3930e8e039a3afc3f707ea1afa0a0c1410ebb18fc000475b8afa125a3acc1230b0606121ddc1c107751d5e0e08f7f07770e4c1a683bb05011d56260842c8ea70cd493c4749895640322edc5030df106060c086f8898f0b6c3448320876f015c06b427f876e0a02073c3c9098e0d2c444806e81b7160437c40c3823e04940819278800f03dc92640018002450485491711d0239fc02882c900f2001c7b7809b0296053c0a290d32362416409f888901fe3fc41a593c10272036c0af91b30a4a4af40c980e72351001e8a080c304fe4e54003427fa28245c40e0807905924e547f8934721a6061c0a6814302e246c482c827f01fe4f0488c813923664a0429291b52352176c25981548187089c11592c92231001e7f880e1235d0006003800100a20b0c0618e691cda429c03c82310e923d84072814f028a4644827888901fe0d2c1ad8139278214948c99189032612cc5fb92bd040e06f421d910f23060114280875181ba10623a4c231214e01e41618051268e43340748187029a050c8c8904f01fe04e409b93c10a4a0d2c8c9918909662fdc3a092bd0bb6081c8ca81bd2502443a1cbc711072d132e1f583ca89030d6c35f41a585ce4962061c001058601ec0e080c30522037c13e875f155608c40d2836f02bd030e00084811fb208c426580c302964e5478744cb9c1a383c09f448180f600041618051090203a40c38749046205340a190091f9a03fc09b813927820d2c292900b02be132c8004749890200049ca814b030e03a403d82c300a208c40a681431f4e3be407f813702724f041a585251f52057c2658f988e7f15b43ab427f852a09fa39dc32d072d0006851800122791c9e1f584148e3700a420b40c381864272381c1cb03f51ab636486f88b1b043c0f6802a8903000411880c38902030c00080e503820b042c686ad052209f40ac93c70e36133c39346ad80a201ec0a7814520123f3444480ff06964f040af900b00c72aac031465b8a0210622ecc5270e7d120606180e500020b04240852980f601440a7814521ea408c07f813702724f041a5852521ee057c877819309974af407344818186039400081c100f603c4265417b839607fa061c00103820b0403d848101863f6c14880df0a51030e06180df268e3b8a061c1c1058201ec061817b1dc5030e07a874b018516360e082c100f6401c0bdc2910a51030e0e082c102f6030c2c6448189024e54792458d84fa0dbc1ddc3bb0ebd120624083491b5a04fa294c27d034a1d7c555836f040d05ee03d817b034a0a447ee44cba5ae05f414581a5079206ca0acc2c10e0609f2073c4b317ed0006000815901cd0f4e356850482b3092c11e91652502440a000c159219200040a58f4e871b0fac20c400182b2432407493951fce05c41ea82910582)))) (q (q (ReplayFast.packedGroup 6 0x15400e800f124a04b420c820511862444498893a840b007400788ed0832081402b805509a62464318885510b224c4431491980ae015448c88d3128e24c620383511de9081636482050c560dcc480c4d311a50816113801d001e106431a8901040a0dcc063805700aa133420388b7063a3bd43258143246a06d4790490192022162096c93111d904a6096812925d524c6226801d001e10640a2805b00ae24be2209070924b23b402c8057124a11340a2891f2075249602c805500b63d3448f8923886a3d2a48fc01d001e1062489c05b00ae01547cf8145210108164638205128908a6114822d1ee5243e02d805709c614ba480c917040a22ea42ec85d117e0814492450980b6015c02a8fb71dfe14247cf48fb82923bb2476c8ed01a6167a47ac4ff0df123b602a8057211205147d848e384523dda46fc8df06d60dcc42848df90aa0df444d48dd80b2015c19a836291ab22ec20388c68a2b015c02a85151df6050c79345158296051481243d38daa0f4c28a407184c601c2468c257260e005410e48cd8a4a04e2104c1bd05a20822464d2650859202e2fa880a918b074c10e41678ae2059a460c04f032e2fda45cc4e907f61afa453c103002a0cdc08e489d8d9a491a44bc3871781221e9c281848c23142c30886448fa718443e9488580ae04e400f80d691071b3c36e487d89c61afa437c40710d716fc2e5484b8afe16da422c4050c3e172a41fc5450c3620d6203878c901f061401f80ac8cc3183c2de85cb091a19843f647cd8caa170432246258296053c2d6439b8c9e029c15c437590ee01d41ba8373119a23241cd85bd00fe020c3d385cb03b60aec327840511710e6e03a83750c4a0dcc466839b0fce201c06683c707b60bac33f4625915225722bac63508550e6e32a88d086eb182403a88a908560e6c4ad88d506ea21aa1cdc39b0c321894432439b8c1210ac437861d12910e4e03f808306120cce0f882b486631af493c42c5a49a09920e2c641228d01d603a88f282eb41bc1a6904680eb05d403a88952532007c008855f023d01d60ba88dd00ea24d444983a3112a212c197815b11be25520bac07512c22374416807f00460044162833102ea0ccc1cd92990a660e4c20a880f122624bc48184df080613c40e287bd0f9a15d4243846d06a2455a407c82d11ba0b1419883330736008c0088393082a203c1d18885106a220a407c82d11ba0b14198817506660e6c011801125320e4c20a85330dd6203c41a890109be0e7241ac4cd0806455c1a89074901f23fc26685a90fba1c2c6f883511ca11c460f085d2873b1b143c1439ba55604641b588a6866705d419882c511ba20b438892ab108a033c040891f0b360cca0e2cfcb06a23f920bac33111ba20b400f801102ea0e740e282c5010a02040418001003e00442b8811f018a004404092ab124621140da924d03420e6c1a89096873b03140418081073a1c449558887124621140da827502b6068484c4711803e004408f439d803e00440e2c91f2556047a0bac1750b0a0b1446e882d019a02141e3806f12ae071449c417588561b2444b86f9073a05d236fc4cf0cf915762de86c3101d0e76066868b11c905d644b86c90df2021403f92990ca205d4280849886630e74198446d88da3f3c2428fca88db121c244907486630cc446e43938b0a05d2198c507058a20b406780cd078e168419842c5858a10aa198c08301020cc4235839302624152235d06b06a245421cec9390b16250a1cdd01302963baa199c15b0663406c1a890a4858b0334010821d0c5e08920bac08500fe008c0088419093105ce19083e0811f157494c4075905a21f40b988c506ee01d441f408b8afa238a03ac8c102b620d41d186c10dd6021403f80750106020428786df0dc21bec1c0889d02ea234413a8fd5073a429c80a839b0536022c0478333066211ac23682c5032a4baa0bac15b0746076c93c83290e220a540ba48e98816172a473c62d0449231644a83771189223635584f08a0b1aac282417390fa05cc1bb888c917b161424e488d87461b04375883f11ce22f428686ab111a2302473c119070222720b9c87d07461b0437583770a1e1b7c460815b034205ca472c3c707b521f61bb887c91c7192c45a48e18bba1de2454c07f01060c44421489580fe020444a45738ae62fda429c85303be0794432485390a6078445448df84ea1c4245ac08500fe1272459c5bf0b99225e0668085078e002a44ac57f035e0612446c5491117137c279486789ba14e4279435584ea11a48bc904f06aa44f23acc07f003e0044040875890bf01fc04180811fa6427c14890a0909317ac35f48478a161c3433e47118dd6020c040839d1c021c42421c64d05712026404850a9083142c2ee85ca90771844323483991ba0ed447d47638ec6191a1cbc6eb07460e5a419c1f1057520c692083e0905f1aac279482d803e04da387c70f09e51e0e3c1882a90531e3c27848238d821b7440b88218fce1c2c35085cc85bb0b740e7821e90370944036481585ae071c128821e902729742028a4a872f09d41cb41d783aa075c35f47cf8f9e1f742d5480b838e095410f4475895a0fa42108d8508e9200e25883e90bca1082400d0d902e242aa3fec48509163fe23fdc4c107991fd601382cb2452047a3f8c7f11eee08dc8a247f1849608c41248f548fd7) (q (ReplayFast.packedGroup 6 0x105a700c6c31a2937fe62285d29bfb102c6d14dfb8a6613ca6fcc52d0a5e12fc2cf4df585ca23126f9c0cb0b4137c640685a89bdf0bbc1768a3a9bdb13a435f480985de2022406c6d7101937ae2668d8a900b165440245e38caa352a246c4df08d2151420184cd09e212342f187c29bd31a744144dcb8dce372a6f3c05700b20d8a6f2c623254533ce37486e719e533ee93d852a928f155467d4945928a15142aa894719dd25164a2854b1bc925164a28cea9bcb14dc68b4de382720d926f0c6030bfe08543364ddf970e162c5bf4ddd941a0ea44f74ddb81e60c826ecc569085d1d6606281b90eb12eee36986d11775375e0dc81849ba70de46e94dd5a4f637126e9c38106d62f0a6e8c6e90dce34da6c5c5531b15373e30186011b9b13041e54dcb8dd234e26e4c62f0dc5371e0f283ad24c536ee1f684308fa3138c6dd471f8e3e1f426afc6230c3e357a6e2c1370a612aee1bb8aba9b87192c3564dbd83ca078c4ff4dbb8ab614aa353c7770d4e0d126dcc3ad166d36de2e286be9b6b00fc6d9c0f3015131761c08c5c9b571ae46d54b3196622d7a6d8c4cd0b5136be91686dc9b5b07944fe4dab8432181a221c455089e110c8f54ce18d9e33823abc64d0ead36a626e8da5880e368e437888d911a1fb2689c4df09ba344a6d0c545080e13c26cfc38716bd3676205878c9b3703c40544d998afa16d26cbc37115b5234607b88d09a5f34bc3f64d9383c628226c8c55519ed363e2a88cf49b1b0c5c1ed4d8b834e209a414c6c5105136263628d890a191aa635483449b131aac4334d87862e1a426c2c61f10dd360e318842a9aff0ec455846ff8dfe079a6b7c041015534d647083449a5f1aac27b4d2d87f6171a693c56b0a55198626686608f1f1e3c27b4d2589ba1e0a68ac6e70b7e4c82683c2e70d21184637385bf0c212a063148615150133e636886d317cd336e1bb8b3c8ff31fe438e886a965706bc5954cc987423082660c379196532b618482bc991b13a40154c89804e005c0914c698d361b7262ec38716b12eae1d083af1379266e5d5899a98af101c27a4c458d561fb2620c6230db91aa635484f2987f186433f4c3d897a19b261cc77102ed309e35584f4984b16f43058840983f134c4134c13836a0f82601c4070ba51cbe27586be8e431cbc3904bfd81fe0d8a5fbc4eb026a14c25f7c4070f1a205a5f5c4bd0d212fa632a8d0697c3107c2f34bcf8dba1b445bf4bcb880e4a225e4c3cb0c0d2ec62999298975b068c4134bab87420ebc4db47938f26173259fc8170db92cd659a8b3f074a26425ccc4d30f212e0e18883da93630e841d789b096930e841d783a713592cd61d5839f131d2cc61b88b3c93372d241d2899a965715fc443458d83ea16323a2c0df0e892c3e378813e8cc3101433047bf81da1efa106c19504192c3607493128267065c099415381ca054a48ac3a52549234616b88d091c7111c471476d8eda24520b3c19302cd2bc6365887c8e6b12b439a473180a61cc2431c58510c52b7e30587a68fb30b943ec472381e61c8a4a7c07900fa383c93d8e0b00f6380c9db8dff28b23864359894e9547034402b801d01a64bd402c82f100151abe2f786ae951f156c4874a718dd623ca536d18b230a10ec7b14a2d8c5a10b24f5c4bb0f45253e2f28607129d212e0d7884a93cb1a0c0cd82eb07c1276e2af929893af18bc21549d58c1210aa4e7c4050b95273635d860293831af41b149bf84a24ec23d5c7ab073e0e944df49b393aa0e9461d49a788161faa4ccc6d50da235d24c2c61b0c26188c6ad48ed888224e2397c1c10e5d1c860e08fb30e423ee20e0c1c111d9260e3138623150d0b3e2028cda840f06f4167820684ff03bc13f49758072492a4b7c1c903f5256e07084ab0111254e2e2802a88f717c43aa41cf839e11ea4a6c94d12a625ec0f1898492a7077c0f08998929b258c4b981e512c924462bf89108cd3071c11246678cce035433446af8d5e1acc35c825903a60b5c10f4043808602a24a3c5390a7a25162a18cf8807b00f4926407181ee01c2493c057124e10ec2209074927b10d47d8493b8fba16b2413c8270b5924e649c844d08a6480249cd1eb08b247ba499c2d105924632498cf211e4e10d4791492780ae015477a8925886a3bea471c43f11c51c2638484d8924709d491248b7916e1172490c6bd0a612466221844f1f15245648a91ed08b647ba48ac45108a6480a3b6c43b088e11148fb41c1888a1104223920e82ab07040aa45138a261db2489cfa1086e3e52488c64d0df123f6006834889133e942448ee48fd31fa447e840512292406874844121d523b6476845708b2480a476d1ff08b64802471c4391f1d237e35c852e9197238c7aa48c38d9a48d245bc65f103d218e32780a7094121860f285d28867192c219485d9202230a102c5bd0b9504b600c800f025a2374091929911da034c2ad85a11226015422084350a023e4a096d29911da016c02b812d040a110422681450a0241c2102d299025a23b402d805900aa08147a685011245081694c812d0ab610ac476805b00aa081426684d310ba218446988b70c6218ac32585811196107c195878b11bd2186098886090bb249c318862b10b9218694c855b01a6015c02a85a11dfd081602d805700aa230c490813106e63bdc430841f0c5e24f2096c42b00ae) (ReplayFast.packedGroup 6 0x5a413d4399865e0e6203cc07b00f23f523dfc2c725b61efa823c0f707c140fe89d864122a53f2e1a88fcaa04703dc16b8324820f041c09c501b807249da25cc4b907e603624efc9df192a06844e549df834e067c4ef45a9896e12ac2d45019a72a0992807c64d056d40362c585aaa017170c2138602a00f1864800c6c310461a6c34c93209ff3076c3a94ea58d7a14b239fc6cd1d49081e1a682070e7e0e2a7f9c3170c621e04928826e9fe3121433e4fed877e0f6a7f3c21706c922de45b86dc9fcb0e441334fe181da12a496e4cfba4ba33ea28bc6c30a2d3f7637581a1074a209a3b9c4af095212dc90445938b261dca7edc7850f49036e32580da9fb30dac45f4937926e04b2284c9370a113f4e26985148a13142409685688a1324dc0968fd3126e034c2d0894100ae142429e8145211d3f4e452838112513f3e19683a107313f2e1a7914a9f5310ec8fa4f7787ae09b27b0c34f069a4112792c5bb0d76106c2e64f0f8d760d8a77cc6eb25451c3e38786dc9d9f1934188868e9d9b02ac15e4e598f46192c1404b498bfa396259acb4916692c3e37a8b0e8f7f0b1c3df4e4d814e3932401c0ff02711fd601487f48253013c094449b8d864a7224cc49b0dee1262103c34d040d1e862f288030f42082a765c30d03e209ba410c6c310413b16187830101ad3b0e0239287023d1d8636887609d8307c493c473d89be13cc39e89149d7f0b6c9a44d918a9e364275ec2bd05760c041444ebb8192032c3364dd7810201fc6eb449f80fe021424f4e738eda3e447398fb89d7304d446f4eb7826a14bc73e852c9ba704d41b1472f9cba1cba47bc8f706f222b2077c0ef01592cc60d78780879f0f3c8d083d521c11cee13a873a86d30da46e98b309d6b4b840054eb38d760d82758c1ab07c13abe21888fc8ccb19941444ead808e048a73dce7b1965392627483fc933326647244eaba26a3ee4116916a9d530e24510c37714413a9e35b86f89d4706140878ea29d4b0cd4165429b84ea0a6a74cc3051d320a72751c08100553a867ee91190522443a74ecb1d0d25375e0628dd69d2702147494e9b9d3645cc7f9829522393a6e74d828d05323fb274dcfe10522444a324cb4d172e2e6c55885c104ea192216ac2d505093a6605c82f905220bf20e4c1c9050d2cee1b9837d16753a5e2cf852a9d270fb40154e278702389a748c3a307422ac2745c2e7078d3a2618882bc9d0f0e8439d4e8585be0a22741d2f500153a06171821e9cff0b9c3384e7d897e10b2733ce67166d39ee63283b5181539e619a835e9cef0cd435f4e759ee2469421d91aa9ce710e47ce47558eaa1a4a738cbeb0f4530861d183a9184139be72e86be8c8f165c3234e6d87d6398a735c3630217042c35f4e6981920f0a733cd7b04ea3192732c10f0055398e19b83390055397619d8e5c9cc3147c35f4b1d8192032c3384b0b963a2c4c2c58b0a9cbb0cf40154e5b8ce21a4a72cc2e5043d31ee26685ac926f250449b858b125931c66388c7a9caf13ac19e86be9b3f044401549479cae152c4a348bd814e22f2660ce591b3e330272cccb307022d7a6cfc37b1b3d395e68885451aad0f3e1e783d121a939561bc8a1e948f291c1b78383144d291e5e18373148d1fc61c38bc484971fc4127824b04723d1a729c57f0d59394608181050d7d393e19e835e9c9b16140b04e4b82020612642c4cd1909027604e81849c931b3c68e4c85880615148f94c7b990a31ea638c54f18e1383e7078c7c99e3153c2a18cf099db15346764cef8a9a33ba5cecb9d24ad321629c8c84973b0a0423b925c95ef007c5ce453f8a9614fc57b4c718a7e31c2676c54119d933be2a08cee9c8f168c2da4cdb8702336a497d075125e3bd2722c57f2525390e09b852e9c8316fc4224e3f8da6302271ec57f0df10f1606483c49c772ca40f28b949c730fac1ef4e3784da1d2c1334d718c1e35c2531c4dd14c538d6658837b173d38ce71192789c630ddc5e04be183ca2cda5cec01102452cce32a8be08e3f2ccc0f28b9c85431c7c1504da3880e186c6d147d38196168a147c60b0caa0a3a2bcc7d30af137564f58dd49c5f1afc4a9c5c312a508462e282110c0538b66db802a9c57012420b8e29805207ea55bc377156d389e1c48a1e9c4b0dac5d04cc199822e82711c1ed03ea00aa1b6ca1f06da28a2707c37b16ed0da65d08cb306d2302a68ac64b0941269e2058d2f134d2efe27482ca8fef0ddc5de429386ee2efa147c6c3051e1c2c9508d15100e165c33f828d1c1d0a3e14788070fce1fdc45982931c1d1fe63fc8e0e9c4303b433c82c726e5387e36e922d116538763c284f297730e1c5dc4d9383ca364a70dc55b0dc513d630d840709e9386664a83791719178e2f18d549b5b078c6d64e078c42019470387109c2f197c3f64d939b262ac26e1c5851b851f3e2c581a70a7a1f3c9104e1584aa10aa709c04500d90a5e14b8c9e8f270de45b7429786f22e4a147c5bf0cfe0a3c14b87931c1d38461bc8b8690771b0c41d4e0f8b7e191a706c13906c5322e1bc8c8a853f079414f871f116520ee373926110d51c7e37087ee8db3101c41f806509a6382228bc50b0b7e20ea23ec1310db213842c5847d0e3e145a27ac4f5188a21aa705c60f0f4d38263d284629c0f1fb432f84628ecf13343b34e0598ea0e0c52e4e0381ba))) (q (ReplayFast.packedGroup 6 0x15342a08cea9f8b16042174c3b8a02462214cc29918763f128cbc52f01fe390a8cac0470a024a1c0914345865a0e841a2519386c20d8c1719130a01b099448ac2e304491ce60ad83a5033e0ed448a873907311c1648a8705201919162af86e28af311a42bc864490231bac19788109b5f0f44790423b847636ba8c8c407080a32ea343c6870df1463e7f785c7251e005408e49ad8a76162c94f497f935a25fc1cf897c935b0ea41d189aca3170ec41d28ad4a05312ec8144e6d80b639b23c7c6c50f1d45ce7c784871f1941ce2369072902745cc4098a50a313011c64484188533021c61d902d05324122017c02f006600d479a51858ebe0f2a8c1c015004a047a8bcc0c90365204e2018812a2eb011c3a85173880e204a8b8c0f1015d1f8e97a8498895f12bc3f14e2d90561a842e54c8d820a323239fc3350e7e38b23b2c3a50ec9458e0788f41807e02aa6b8c75f07bd35663668e631d061afa11dc239047526164c28d710c3e18546ac4d71930a35c46b24daf847608dc1158f409ae326146b847198e32187c6d7458f80520a1a29ec025002607ea150c2a10b99146629e812f0b1e14628b0c3fb0861271e32589c6a2b719341888694a2a701143a95151866a49e41b081f7026a00aa8a6c69d0d321e0a8a5c5c3084e17fa8a3c03b03fd445632782bc90370cd43a983db06be011440d502987da4bd27fac57b0b713fbe013801702393f8e88a8ff51fc60a347f74d218b163482795d1472052051479551478296050c77f5145a4d61682890c6bd06c137067e1844d1f3936fe12c83da987336fc6e08c38a11f01dc160829126e50556164815491f7423c47d4dd9865a0ebc0f28344917b4e2c1e147378b063762399c30907c11c6630f85d288eb193c45e446f8caa170423a4103a4f2040c01f81830156160408f416385ce035a001c4a901c2121c2b881630e6e1ccc059871908de000c04b43138ae20c4a88ad11522ea0a54890511585320a4488a513da4f6126289dc05b01ae008c216513183a6087a896c5f10c6511ee1f5847aa2330b641eb9294a22717ec35f45f98bf21afa885c33b1b5636da87cc1d7051143ae2fa821ea05f0b94260866aa04f49bc0af5021802e4932085c0171b990426084810a9f8f015407b80d68f9703743e544b593ae15a20aac07b02a91086013813687cb17941f284b5084129ce53985309f873f0c7c8844123e53f0e21a843b1f5d3d8693c8cc9808a047a3d8ccc9073e1ec2664ccc916bd3d5e7ab838106f231b27abcb4f070e2d9a7a2c64d061a43aa62dcca718b60ed46004f2997f6327c1da8c529db7147435f4ed995da2afc1da8ad691f723ec7948145204d23ee0a788fa987730ec14a828d1f8d30ee7e18291205d2eb672e8360969317f43fd49718b0a125a49cc14b028a4082450c6370d1903662608b490bfa00a406c446b802e10b2122c3ab175908ee11d910b049e3cba11dc243048a3d5211acf6108d508be11781a7034225aa117ca3d033e25c2074c0e9045e08ec11a80e9045e08ec799424797be30dc1da8c7c848330ec5f383b5190d08be0748241048e08bc7a34235846a3cba01ec0f70079227e22084351f2921fe845814321f121e622591fe8347068c48a4843862e09ba398c0cd018a09ac398826c8f371e6c44f83a310f1134626885ac906701fc04188328f370e841d6887e8ee30e1c1c088a08123252c30f80908ecb1dc448a474582720d82398c1f10645184636186108c8f193c91a4393872601d2256c6bb0bfd11d614d82750c8e1d921f4c21704d909e603f8083108509de0178744849b18242238938847708ec12682472201059e76c81671daa0a3476d416785220a5479941339e8a19047ab412989c61564297409193aa2582046c18f01fa0fa425685110ae204cc39884750f364c14518816702c611bc13b8279011a0244094510f842e180c87bc6bb06bd3b6676c8f3105323d6287ac1431e4543be07980aaa1d707c415b50e987621c2a49dc83f127543761018264a1ab48b42e750d3842e18ca6dec6070c652e264548074954b181c31b4a15942a2e240f08aa4962b36f458a81df14f1433697885caa193089413250bb8b7a21026a0cd010a8a35026c7c54b1b1d2cce599868c8f7f03b43df4ff18c7618023e6c6551fe21f322b7c6cb0add42e630390b306b21afa0e8c2e3259a08740e89278a16f078445950b385c62312857c6cb06c639ac57881389e4f1b0c930429b87460a6a3c6c78d167d1c6e00a871a9d7f00fc058472f8e5e00aa599c4c31d7d232e3098b32845b2b946508275183103a607488cb1e8103a60748233045a4482074d10b047e4512027c04d009d014e07280e901da3c9a027c04f00a63bda776c18f030e3bb2289c513226212ac8964513894e12d489941e781ca0b040df8031051a08fc179851303cd06a62d381a8a15b1bdc0c240ef8dee0ae201bc03701dd42ae74183ed001536166c2854b1b5d42a62bd8559214f011c21750a58986425a108c211201600aa851c2e304390b861708288a143085c133509f8c621b8a54ad09f150e186c54a509f8c4e18846b2509d9292224c0f288aca133035c010821ca12f0b9c336508f8286052c0a68efca1131b2c3cb50778046105a83ace51023941c60cd857b0a0216e282ac1d70505413e14882c105e5062e0c590169fab) (q (ReplayFast.packedGroup 6 0x15c3118c41103a1c343418441124e140483f486d8032003c08f88db0e32016c02c80571252235c098854110da0f5c45588f9069a410c89f903c91f322ac02b88f9227e41a2455c05900ae01547a48ef090db04c402b805511f61404493485587ae0d92428c8ab10da21441bb88dd10a922be34c86a30e1d2146455885110d921ce2be878a8e3322ac43991f1115e1c642ac890e8e331c6446d88af0ffe003c00c91f1023a24a46098501124e04c446e88d6924f016c02b8055124e24bc8b7907c982724a48f880551826016c02b88dd11ae04c483f8efd0882421a609c5330a82243c49447198aae47c4457857b11b6016402a8c1303b61c6442585b508ce156413686091bce480e1bb8fa9118e387c4674719915e304c0ed91f111b6016c02b80550032003c3ff811d07c216c422283ff09fa23742978fa906ee1c644634c1380b20154132485187022142457c95f23e2304c1c088ae9827236c0638c1290bb217428a4c138232304a8fec8db0032003c8fe51f191b6006400791f123fb1ffc08f51f180b601548edc91f231b15ac2224f49869a3d22455c389231a0df446e88aa90231374408518d86e646328d6caa3001e006c8d690d703f547569e583dca213090c11b91089243016c02b8920a377192c3c551ad801e006c0fe518d8712235a878c43b21e145f60bf875c8ff309d43fc513f8876140489f516f889a3bda89fc05b00ae01544975115880e16f48ea5111814e4452692c6c51a4943f60a2907e91b743f446d50cd8b7a137436a8407219923e602d805900ae444246dc8db06de23e288dc55f151e1422435c8c710d6233a888cfcb20c53d2602c805700aa3d241a88ef2a1fb034402c805707860d92799c2311e6543ce02b80551deb24e477a8f2182863c8286bc64d0f15432e2bd85b4a13716f469785cea10b15a447d50738caa19f26ecc23f1ea530962de860b0b9502760d5809c955b1b0c61246ef8fde1bbc6ec498993120ebc5564fa98da21b4c45f4a8b87460e944c546179516185c3108d5a95172a1c3078a8a913f227c7d98fa92401417e8d091e8a0b344fc11b8f669beb1aec35b86bd0c0637d42564fa184aa36f2615c2df244123b606a83c6913f23b444f8fa0962b13342698c2a942b47a48ed864122f919ee58a8a148ceb19d433d91baa0934edc15b4c618c3631826afcd5f1ac2186c6bb4ddf9bbe2e323dfc4ab0f7d018e0768062952b03d41f04983952a187c4c186291509404e25584b70962481a43cc43910f13fae8fb9203086a483a129c25325913f3684682cd20a10b0616091ad059a45ba160c2c1058e4632782c14321ad237e1a78c0a8e5f14bc46f86b50d7a1cba6f6c6c30d8a340203bc07b00ee01f47f5472f9bda1cba776c33506c10f461e883d520ad1cd6824905f0c824162236c46d20e63f342459084894f41bc831904b0e6a4192252c4a7095612948fe4c4da1fa43cc2f290ca933f2e2c1a28c4c832b0e941d0899e83233bb478281891dd5062e0c5818f0312065484d418b8316061c0c8901e8317062c8094cd18bc6353265bccb7080e33424e5c9cb13793f7e8888fdf0522446a8c3d1fb230e19048f8497d874225f2923cd93248b287c91fc1e103c62ac2908c35d122946de8c88cd497cb46dc29c854f17c946de5ec854317b93f6e1c08ab08cef484433b91b691d3102c69788e8893b1aec3004043893a010c24b457989c2056c2bc445d8a6e4a247ed845ca473183c2de89ce8a77461430343d38a7613842c583d2968b1ba43758b44908b187c4225077802241da122c4d3048948d603f82b49a0f0f0c16c8d06a467187c51f484f819a397442748c180920e32383c707118148960f581f30055272e91289ca909f213c5d6522f890e48ba918c4e3024948be2528088a44b0ed44d54a17942e489250dca1b148a0df45ae4a1b87060de450d4c97870e325a916c5ef06c548ae12c93b70569285e1c18379142d48965ac837d147d488e62e8c9d06f22e42910c6b10d6e1af487c521f875e0e945a151eb8d761adc35e81d7276e0b84300504f87421c2a06dc6cb01b5227e21f889ea05f037c827502382321d622fec5fd205d3a669808e9884af095c811475b8c961d6a807c311201d266636d89989d131934744516382fa458a03cc07700f142a627190a89d1f1acc3338603098249ec84b800a9cef3a3c93d800a8feb008c3fa4e6b867a39aa710c4ab1c411e8616887a0851f1b9c1474d93867e364a47bc6cd1ced1dc63b888f699df155c6774db7867636da540c61f15013f0e3258bea877703c41dd4dc1808a4a6a6d8c57d0b711f1602281fe812b037c3e28094888b36c47e18445087a10dc7c74db19b62370422884491f3537068f584571f1536c66e091ec98d3045c08889528f1b102c2a3878c908b1b0441592a30e3a1a6c42247df8aa236c43ee87df0fce20646348844a4131f9c36088450d421c2a70bce17243d47fe326856e9d630c54758460d8d9e183495141d9843207628ecc07107c147568d58bcaa36b193c2b751b3898619b237fcfef082d04be37f8716825704bc09592eaa3630eac41551af8d86183c2de9261139d46ae62285caa3530ec441551a58afa16da2f3c5bd0c1e179a6e0cdc123fd23862e688e1068946866ba8d7d0caa35ea8cfc35d111146261af813696672ccc34a4ceb8aa6) (ReplayFast.packedGroup 6 0x44fe1d083ad159944c64658600944b0e241bb837f0c3e2892890c1c7043d446e0658322a1eb0ff442c50f39ca2047a869c6eb0dce306a84cc4eb1d6d410e19f83ad131140f618487fe9af31b9c6bc4ff99d32002a7ecc0a9273e3a727e9cd6f05713ea6304915a9e9320541ed4b5b87022d6a719c39f074e2d1a60ccae30746305a572cae507463062622c3351ec22df69478e568ba331142e8437b86f62df2646c389191925fe4bf8e33074a0ec45604f2d8052367e00b81fa86ff0dfc30f8d9e9e3b0e045cb4ef1802602b2771d12122613b1627185309b3f18546ae4a0b94160eb41d089f28c530d4c225831c86ff182431186291b3e456c9ba8ec506fe024430486cd066a1d4c8a9853d1c26232c1af83630c02180c1df8dc10cc6055c06b88370e463a62762cd9f0c4618a4304915b06fe3a8e19a87531c26398a749c3811bbd282e50583a313dd36b66d68a129cdf032c2cf4e6b9b26287a1bfc61f06fd3996365880d11550dfe544837f172536066c0869295970ea45654d819b0217e437a86948feb005c3fa4e6390060d8a6acc11b1ab139762bd86b90b86429c20b81249c670eac4bf46299b3e0e1c3144e2f8dee1a32711c6b90bf614c26fdd0a91bf518a631492329bf7105c9184dc18d72149c3014d9f8c4637ec6e082170c12367a6fdc6091bcf0c5c85083e91bcb03ec3c04dc18c3e31726cfc33506be39a49d78e368c47187c3114d9d917a3a0a6cacf61230604d400746238c46359a6acc113005532361c38a3e98f713040b14c698dce358a5fec33517fa30e2620ce6b1c1930e642887529827233c35f4bb189d2231a5d6c1b1167f0c541f04b33901a0152387c54f0e1d2ab696781b49547192c34a495f8af6257a547c5592461257e2ac85b492b3192c46145e1858e17824a9c309203232b24a0c57d1139075e0eb82868127024c61c49378d862102496c31b0d21051e14c814702cd11f60ad847c925307941a24927862a0c0c06b492189c6231a48fc5f30bd642ba48bc0cb0365243e0b3814505311226236814500330064244848509163b8a482cfb9028a424247cc3250569001e135800704cd00f6135803d04cd23961338fc704d514ee35c86bd0a751cbe869826e815f03cc057400f801e1cba46ec00f1b81236e0079224909f003c42748d7801e31a246ac00f1665234e0079150919f003c64648cb801e254a463c00f1c5d22fe0078d588e7f003c39f47cb801e1f2a0b1c00f02c522ee0078bac9157003c7374211801e0842452c00f2131226e0078ec490f7003c749486d801e3a8a435c00f1b3d21760078e6290b3003c72e4851801e388a3fac00f0fe920f600793488faf003c3eb45f7801e17da0d6c00f035914a600785288b1b003c2c641a5801e069241bc00f2521035e00780d68057003c015480d801e48a23f4c25f0d211e362b192988f0f079447045098c32102c28484f28e5b193c35647198d9a0cd48c2451588161e34284c69b0d3a22342e544f39b3a2cfa264c3b31f9d10262a7839c8733056c4458787073108666fd929883bb193c05382ba825b3fe4700410983e20c24137934707c1034e0bf83e081a30e8c55640c7801e38ca02dc5ad101a489a02bc64b249101562078fc48097003c08a8e64803b0864300401b821204e200cd1731dbd003e00788db0096006c00c871911ba4a642af80c323fa4f2c3c4401991b6006406888dd003a0f1c1ee401d8096006400d9279025a16244909299018e20dc2b14019809600640078509151e048a00dc04b03ba006c047892c80371c6420484c90096016c02b8941025a1624396860900aa247c28a853109b6249c41e801b0fd2034c27981430039034e02588bb122e0dcc4eb8858803b13240ed87c30f0a17743ee85d318f6241200dc8db0e32006402a800f00961cb448f811f0d922a8c069801d0036191c0fd92f504be126409f83e0907b20f420488db0e5a03442ea863504be239241ec0190e32015400788db0096047c00d8d8303f645f48d64837823206d2396c42b00951c660ee84090e5a012c54787188e5b3f64452440980964a6446e911b0e310776025929903ba012c2af840900ab046406381b500a910260ee804b223610220eec1dd0a0e14520eec91f03ba236c00c800f035e047a38cc00f0032048a33fc43b22ad145649b804a89af170446544c99762012a204d29900951006780814b2055016677881431e39012e38c88db0802257c025805900ae0e041bb805507ae0d9408c889a80ab015c02a88fb0a020772200c05b00aa476c025895f11b606bc00c800f0246237448f90f306ee23520eed0f300b6015428a8927086a113487a404b8e32236c428831700ae015400c800f009607744ac8401023e23ec2ac8fd31281077642888db03ba012c46e8719062e015c02a8019001e047c20088fb0ab20ddc42e440180960064007811f09c6031c02d805714e606d20eec00f00320472025c00f0032047446e804a825705140a18f2c809721b47d48019001e047c42888db0e320c2418b82eb06ee20f443d88bf11a6150c02583b100ae0154396814b1b2a3792025c377117e150c38c88db10a20c5c469830910f620dc7d482eb0096188c6208817103a1f9c38686830cfe135c26488cf10d6231c9018657080210240ee812a8e5b3104455881f02a31cb40a848ab80b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c1348293128e1da41c387f7070e123c149c119007a1da434f42698aae09a41498769070e1fdc247c615007a1da429f8835091d14fe40b86dd0da62f12149c76909c6044c08d8559232e0f0491884270852105c855864f1066392a134c03d0c2a09a44bf837109e60a4c08c853e8d3f1a7c1bb86df97460e944d2469f87560e7c1bb89a28a6b324463b8535190513ce19a821706c6043c09c4293959a0a4c36e8817156625fc2df81190d3e1b7c1d18c0f09e6304236fc6c11b2e2b744088ac08d3f25fc14981190dba205c55983a9073e365c56384f389ba38721b8c37115ce0e8c60d437187520e7c56842938da21b4c5dd839f175109a63b4826917ca029467c803d0c2a0a4c24784f318de0e7c1b88ba4891f31f41cf8371174d09a608c82688527327c1cf8c5284d31da467c803d0c2a26d414982691b0a1eaa134c1f104d225a424742938d3e0a4a134c62d04d1123e2ab848e8d3f0eac1cf89b6891f18543b48cf9007a1b7440b87e7137207c44da8cb51d82123c34f8c6a891f1aec30a86dd103a1c3440b8713080a1b7c26788b7091e194c20e80870c0e48ac2564cb5936a39044d7cc6f0d3f0eac1cf89ae85ff085417f82648ccb101c2028bc7026232d201ec69f03e21b6c01e866506122c1c071889783e20c2458389ab0826030c3ff856b112d2c1e01f8039245609924d5c30903e2046408d833324562c1c05546658d3e19944d580a485131aec803885c814b193c0f88ec1066e2ee406180a5057a0a2415d4bb983ba4444144c2ff0511038e0f880e3276e0cca4d5c69f0cca25a63278ec10d6e175a332c69f0cca1da48144897822a0ccc2fa825b0889199634f8ec1007a18b43b4811b112e155c332857b0ab20ce435b86bd085e3e2c83b8e4a912f1a7c3b48cf286673b040f88265272a493419980c92441102635d86bd06170ff412bcc3d0c0d00f634f81f10d9a00f493c8309131e47ac199916307c100f630a869f0ed200f45dc8408807b1a7c084869f03e209a436d86cd0c2a00f432788331d82046c35e91eb10ba001c071840f04ae3f141858569084e227a185c5810ab2125c1ca889e84d319341868269272a0af201ec69f03e200f408c87690d9a3b0408d86bd23d6454418580ab05761bdc217853312d21564332c9ab112d00f634f871b007a3d1418686650d2500f634f871b20ee07c43668ec1007a356428091eb07d6454412b8720a2a307c48b983329c071b3408d8e029bcf09bc8f5827f06651a7e34f862d235a379c8d6869f066a085c1af862d07864ebc8a851ad8d3e44fc3f84d818c5a49ac0da80f51b0209b289fcd8d062e18b48b74e3f880e2f1a5f2c6db17c9308e2038405184535e636684e32152044c4634cf38aae25a66e5861512d11a7e34f8cf31af21d4c0ed86150d82142c2ee855725461a6c2e68d6699e71a7c71f8d790c2a33ca387c0cd07851a7e34f870ea00f109c3034b238ea607b48a988cf22a60cd410b835f17fa232c213852b214a181a34fc335042e0d7c1d9875303b6155c6e586150d824a8c803869f1646314c1cb8d62a1a70cd410b83630d9a04d45df88508e1f1c3c67c86151b9633ce2ab92a28e1f1c3c67990299b961854204c557081133ce08c855909c642a40928113232e109c2148cf3078242ac72580c5105a06cc92688fa9c971b3473688c699e70e4c73680c68e1f392c36d89470c2a102434c86a30e1e33ca7eed27b205214c2725c557135537865788bf38b8617146ac49ab8c2a1b046e592a30da62edc5f984d31fba04644d54ddd884e3e2a638c3371ab11026951869d0da610245ef496992d24a8a5f2cc7106e22f925dcc6eb0dce434c1b88bb28f071b0438588170dba1a7436987831771305e23b8de089cf1af427389f589ca031a4b4c387177519de8d68969076227ca1d3cddd075a0e9c4fa46758cea19da4e1c1af0afe392a29fc6db0a7e0ea463849b5938626d41d58c169c6738cc60b83a116b135fe10a8c37a36637124c7c64f131d270e1cf83a51385248e6858c3718fa248c5824327855a0c9a4c7c6cd03e20c2476091eb056d25ee6bf897b0746263a824c1a10b59410e09e88fa9d9b1af4462849c9beb4edc1364269a09209a260cc01503d63b32572c6b11be92b3e57283a9073e2b3a517c6eb0dce28ba566cacd1831025601a80949fb347c44b583a912c53a4674883af075a258a748c965076227ba020c0411fb119a618b826f04da19a417183da982b0e8c60a47af9d221eba7f2c58d168d3f4e08a88cf232d3e2e35e83391c852d1e93c811510b91fc61bb87f0954f44fc5a383a3154d2ace7c583a9073e2aca7c5cba307462ad2664c377070e269264cd27917eb14f466446239e8a07c41868fe48c2b185430f862306fe0ddc5fa4c1d9fa60ada5decfef1bf5289632785d6912f0ddc44b47d38fa616da311ca250c45248686b8f4528b2002a471c6cb1241093612688e31f16112c7cd4ae99a56162c68d4a21870e2882569cae3193209d460b4a25944a187c5de4a2586fe1824512831722de36324cec99d073e0ea4569499d95d20e8c60e49899312410c1d8899ca3fb1a8c27851f187620eac4fa51db87620eb44c74763874609d441486a50ec546b61d283a312c52b361cf83a9159945ce9ca826e977b0dfc1bb8bbca2df0f1c8a8c0c9042a38da5dec3871779) (ReplayFast.packedGroup 6 0xabc439c34719310a8e35986b700162c941ca8eed137e181a01ac2d912b600d41908c9901961aec19b8d9f179100d615181f7055e0a2c4ad83d7273e1b341a3811f164a009c0808419006a0e542f688fd1ca100d694c85630c0e1acc4398431006a392e70e88131271256e1eb86cd259a17bc1ae808d1ca224ce1548143054906467a584351e9900d60278dff03220c4c0998cc3003210d401a893312b63e8a04dc09b1c873de43208f589c83026431a4e2d8b661be4140800a9c3b08dc33fc67f089a11048aa467f8cfe45726ffcedf1dca10d477041c5a27207148a04df19eca3eec3208fa69bdb0f342224de79ed610d47b6413382663d3a6a8cf511e2235447b14db384da24541ed4da984c2365e01c80c29aab3ebc0a48efa81330264215489f87be0936126889e8133026494c47b9804e12be20c844487cf3e647cf8f0d07ce12ba189cf5d1f2e19047c640998f1a2eb431e878d07922b148c1828719ea2eb44eb8227067e34840088013002e454c01f8045018e0f7c09e86b71a76096404c870107160c4c1ee92e30b5e195e0a28273125d16be6aa85af086a3f2c77b45af925e0d3c7bd4313860604f44eb83df158a05a41eb86570ca21e2c2d784310626052c0a28939089a4092189c4891e560c4c476866d0e2e10d47cc8fa30c823d7a38bcf21125d0c4e7cd8fa51e220c4c77d46578afa126492e85b681330f244eb878d23062eb46909153008a34ec12c8303027a005c1ef804f0026004406386b7007e00b4562828719ea1694113833f0cae0f7433385b30b624b8c06b878b033201e42518651090602640a28061125e4d7c2268fcc813301e43dc87171aaa02646c2ced51dae081c76e4d5594da3c447a88d51817a3e0232bc9d70f1a460c5d68d2122a6011469d8303078d09ce226843b20f90266070809926be136413986571ed134ee80683da9a432b1436680a9023e030c19c8105251e097c35f8d179d320f6a67ac04715bb2b7420c4cf394da39d48178ee499873ed47d286411ec532d6309861b1ab9320e7d58f670c823f02640c4d31745244e3b689128b6b150453444cb8b6a1c8425f84ca925715044954c778ca236cc24c4c6b8882485262bc353063a10d41954c318236493260dd2d7167e02a260ac5530a82345a608c4e71f8a103c0898c0f98e2031a33ac675243246e433c920e82e703540b94c0d87b62ab41f0491f8856275c75d81b507ba0f845fe891f279505ce065926b02e5229e4df847f114e49e248fc6cd0ea6454c19a87f510060d8c0f784f90226247c93283cb0bde42e25d2cba51aa92ff67518aad15852f963a98335077e44847314ad18ea607b45684bcb8d760ff2593d31b164d11a652b846914e92bee618827515f52eee2038d2f10dd2ece6ab81a113d92ebe8c5839c975309d45814ba7899a339a5d2cd211a752e8e6f88682973b2be467a87f9185d299e52f8a851b52299a592d279008a492a591c5fb06c52c1e1d2839895cf101c6ff8bca95c3011c0a08add804e047a56bc0e30c752b46215833522a61d4c0fd82551cc52b2e3dd83fc958f372c60f8d5090531b1428585dd080e172c3528828958b0c240f88b0701851176267845c958747541f04ac193d2317c39e8d38957709542f78e80957316f4474445d8806107c22e4ab78eb64bd492e891723492ace4c3848f19852a066cc934f0eb526f65ce8d9885970b2c46588aa936b1b3c3688c808a7f14fc9514485890a122c80446dfa5ae16e21c8c3910dbd1cfe40b88190fce1cfa2a3c07f018a033419282b8873f0a4c2a389b5073e2b2a4dbc0cb1e81106e194841a936b305457049ad884e26ae2b58e4290f715ac7c5486390c611d40f7887a934b0e7c1d489f29347218c43d8474931f0ebc0f1896a931b341491c8cb8930f134c8394969873e0ea4561492d95b20e8c606492183e20af6326830d0579247616b822491df1b3471e439187560e7c4d142bd856e0af41c8901891d7017486e48b79ad60bbc59248978c9a0c342bd83c112421a42448c64b125914562a385148c2f2a0430b47df8d6247aa26bc61f0fbd06a618884d681d703ac0d4488f8746476a00ec5c5003920be379888690231b046f6476582fe13fc090473f8d8638b2389c6eb0ec91b4e37489ac8d2f037c847453f8d2e453228bc6cd0e7d023619a8f6080fb01f404644f38dce145a001c1930005135e12f8e12835306340d442078456081a14fc3ad053d123e36a84d6807b155c24782690e2600f4087875303b613cc29f88110c2a1b6c369882f1122223c1d188ea912322cc70f87ed0d3a1aac62b891c8da7085c5fe86d3201615ac12f87fe905f22441d188ee891f14fc408803d0c2a20bc44b848f06ee2ae41d18bae912f2adc1d18377174d20be55d83a306ee2eca408c1190e251fde02380c28e2700f429f8713074a0ec456b4713937a0e8c4c646d3a1a62c8c3168ec88d3f1a7c1d883a3136d1a7e56883a5130d14fe134830903e20ccc88886db112e0422199c30903e20ccc58380e301850cce1848ec103e21b344c78de681c7046c18480e3066626ac9db9150891f361434e8da484d3155c134803d0c2a25fc1b881190526123c0ed8acd1166387c3f6869d105d123e01e826912fe046414986150ea62acc36986dd102e20d4566429385262b6c1d18c0e85270ea41cf8ac484d3)) (q (ReplayFast.packedGroup 6 0x23b41e54a758ace158c31588c10afa064472580350456204c38b4a57895e00b44bbd00f170630ac93c44af805a12bc6f292c8895f12bc53a802d12ee0c5c136869316921c824bbc4af12ee295c53a8a910dee326419b81fb002e1ee43904a91895e295c53a802d0d1a326419b81fb002e37343904a758856159a52bc4af22b600b23dcc3cb256a49aa2f5c413088912be52b802d095e18b40fa85eb0c96104c08f802707be11122f5c02d1b0e1fec3dc811e895f21cc52b802d0d9a07c40fb84af19de18dc1ab87570bd643ca257c02d03ee295c315811f004e0f7c2574a5794ae00b42b386310c560f6c5f2887314d33a2c3ab4a57805a0c5c1888bf48fc749ac3f185869467159c2b185b319321adc3564977805a1e041a3875d193115e624e86530c2a2a1c5348977152228cc52b8a750b7e15e269cc3951b9a23f43af4d258c0a38bc2db84bf03f600a41e54d1fa4f233b619b8d3a958b1f8484349e993d23d4a560c0450e0527a68ac844d22cd0b2616482d11ed1230647683cc813708c411b809a838b04cc12481c482eb40fc1a781750c8240da3d4c7a9046208dc7b947a99ea609248a1469f8d3e0d441a690688d3f1ea48a7467f9ea6457c2209166811322a40b18756805b00b40448ced0d3e19fc788842b0ace357c7a78d968d3f02246d4867f9dca0222200cd090806338a044c69f01120424460412b825610020c8c67f03211a7e0168ced0d3e066c5608d0a8d3f022468f8753158a00b434f8ced07ba0ecc69c8c5f1a16301c1cc89e89a3f02240f888c1805a33b46e5869f1a16349468f423f9f7244d4755823f08fe46e2044c02d19da022446086e31abe3cc2460c63b253202262b3842b011218d2151c75311da4bd47ac408991820a8c2b380c3002e49e421586bb0ea6158c04483dd07b606c44538e2c91830a8c061803f002e49e435b87f70ea63c440168563128210c47ac40898546030c00b92790d761adc35e87530d9a022472042a38ace10ac15188c11dbe158c64c86350d760cdc0fd80171b3e0f741ed81b11c5b0c8426380d51791367e35d86b70d7a1b347458e409183454c8c181fa8547159c21581f70c6a367c76f82a31eba106446083f11d16181a151c5630d9a0f741ed85b3273e0abc37c8e2d054612f475a4f5d8ac63d742d9802d0c6a367c76f81f71e221b3408f80271d1623b45e492f50d6625040608f589ebb18d46cf8edf03ee0f849cf8f11005a158c08f80271d1623b45e492f50d6625047accbd106e6294e2448a5297a312245e84d9f9e220cd478183610be6256c6cf4e299c5210627a1c4a10f453b7e4df92cd07b500b6366802d0db618542b38cef1dbe3d0c7888f4f24f21adc35d803921e53d3e13080fb1e9b43ec0a190909e874dd476f4f4187d61c8279cc027002e047a79bcfb923ee11349074edf9dbe00b436d8cef0ace1854798cf11120908367b28f531dfa08347c14f21819206d278cc35121213b7e04c802c9a2740d48168641206520c67f48ffd0c823ffa04cc6db0c6600f431d402d8dce00b476f88310186159c6778f11008e00e401f89051ce6260c4c28395066602624e6c49d139a109433648319a2603ec4184d13805a3c4467785671dbe23ec022811f004e1064482898303e24b5c3738d131ce53c4609e833516493c362e18605187a0ff2784cbaf0c053b7e78480c3007e00e40238753027a00b467785671dbe2b1437384451a270e5404cc489093232f468980989e0f49ac7834f099dbe00b412f81f504aa09842b38f0307b623b408f802708323c1e1e584449e070cd47314eed96062eec5904ee580724d1c82393069dbf00b431d4baf8ebe49948c24719866a1b3438c875f24c9026665e8baf13a100b604c9375005a10aa76ac4190499093e1278c83047204ca127c24f046e41648b6864122c900b604c802d0c6916be1248243046e440203ecf391e86190479840359e6e3cec21a8f34805b00d494c83c924f20cdc3a980990baa158c09e80c3008e00fc01685f30be20b8404483dd07b616c497182db187a1264728801900fa064411585af144506460c88f509ca338744098ee481131d4c745402d8792030c01f8047005a005c3a9813d2532158c93c83370d761adc35e80990d9a0cfc72083dd07b603e42d892e308fe06643038bc9072a0354251922106420a2c72884990266330c00c83131b0a01440708813011208ac1688f429ca3030c023803f09321d4c93c833707b611fc09e8a6709122962720d0b31dad01f67778f071e6e3ce476a8f3100fa3cfa533c243046e443487f8641220500d604c86cd1c8200d41ed887303ee299c2f585f305ce200c08f82f11ca1299e04c8e41006a07dc1ed8d9f2532158c1f085b10b6614cc1a38803023e0d8c0138a670d663b5e4768bc894cf07dc08f8027083204041ed8d9f1006175430486cd0f1639444a080c1055617b48b08ed714ce387400c91b706253b5e2448ed71dbe3b847768dff1ed23c0c78c8fbf1f4601f47d64eed889a3b960a2892e9dc33ed40a2908c9dbf19e46618e1d14b13b5e39a81451bfe3c247ba8f6f1eb201f47b64d9f8d9a4b342f780691ca2023201ace412532158c04c80350be60b6c6cf83dd01f216cc61e84c711fa0abc3c54d9f8132390401a83d70be60d1c592836325d900d694c8563006a0f742d982a30f16) (q (ReplayFast.packedGroup 6 0xfac1f684e7027a145e11383570d9a0d1c42485118cfe16742888409940e0514843430f805a030494c86af056607b40fa83570d9a044c1a38baf08890a0e0f6835725321b34181825104be0a0c7818393027a139c6088d59120a19444e685db1abe1b3478683951a7237c422987e28567030494c86af00b20acc0249299130618ec0368f03027a2412159c0c100b20aca180c3951ff22eba159c02d023607ec03680291e063c1c8214103818a033419040c180b215a44eb80c117fa0f6a071c191046238747b68e75086a3daa060c02d00b215a44eb8501273e0304328811b09fe07ec03686ad00523aba060c5810d9a046c27c81fb03961bc42504059805a1b3407180c102261d4c93c8977027a1adc19b805904420acc3cb89410c6a10ac11d86170b6a0f64482850107920ac415393cb0cce05ac126839514a6461c50a8c83089a45a485e80bd2331016601680c1023649e419b86b712ee1d4c07180590af62504187855f15ae1f7c08183e122c60ad2081c6bb060211fc4e68dce80b300b4060811b12ee49e407181030dee193c187805907b30f841ed916318560ad2187c6bd0ea64a64217863b20ee39b45724059818249e419b8753005a038c23f830112ee140402c8085072a10246ac4059861e01640da83dc80fb299c03e42ab8b3a3caa02cc0c124f200b408180e30ea623b41eb856908561404153811b0c9e43bc19b847f027a0aac02c83d90796008c44d43d98d761af41fe885d0912215a02cc22b00ca0162155c2ab14a60f642f8807d028a344a1ecc65700690aae1eb80651dde050c78d4103a4f20cdc35b86bd0d9a3af408182b7185643e410ecf2107b1040e93c8337023601fc6ac86b712ee1d4c0718301061e11fc8778103139a1cb431d40c1805a038c10e85170182456c4ed8636818300b428b857b043a038c36686350c8a185c10087971282030415582af07b64b1c12585b514ae2c1e401890494af00b4280863514ae29d61ca824c8b6b155c2da4a57805a200c31a824b0c8a185c529824d0ff629d228bc21d0a2e0c44526c64d0eba292e0da8723963a1a4228bc21d005a038c159c635056610ac2b443b98dc6185c42642b38dc6185c4268e390e410876016821d010a0e5415983b9062219343ae8b8317d606c40b18690877307dc0f780851ab2009c36683ed101a04942af8bf301c62b5c4c182010f2e145c15783db1dbe18041738f0c8567087401681ef010a35641f683b906220aca1dcc02d03de292c1f086f114ad0ace18082af010a2fcc1ca80e30d9a30f415992430bfd0ace232856909fe1ab41dc831d086a0d4a10ec1f703de00b4366821d056622a4326875d170620348ad8a4d03623a1460e87230eb529363268f2124d617dc15c8b390d2230ac42442b3843a0acc526802d01c607dc327841707d62c1c94c863b0e412c1e1598501005929360f7802d0d9a29343cb83e107b62ce403f83bb0e47103c6ac47198a06103c45a8d58856708740fb81ef005a038c36687230de20aac32782b307c2295c08983470e324a640928e5d0c7613944068baf24ca033433685fe8e3300b4378855f0c76260c366811309f20d1c40187191dbe092c1268a5302ae29d66419187089a051484547198e32093252bc1f703de1b340da80c517e620341a386be8e4708740f7802d0d9a295c2bd879707c20f6c59c87231d0a125c60e4a57843a29360f78a4b87c20f6c790926b0bee3a1415c421d805a038c3668311055e0874215898304021e5c52582af0d9a176a525c42b0ad2260c426cf370d5f155c60a421d862200b4071863b253214049cf802d06220abc071863b25320c040f786af043a23f427f86ac8d5f4a641808f03022613fc27c86af21d605ac35683fd04f6002c59c82a9053a35640b8884c8f43416c0a990528a233e7477e8fbb1f6e3e9c28883510f4128ce12f842a9457275c69d4a07888243f24b6c96d1ea211448ab496d88ae11247a5493da43a339c6868c851aa512be30390b908fe0f6a11fc1911ca200d400c822b1456288c526896d160e292a119cf93127a3e7a074ce3f179900b601680e904664d1c3c04233a6ea03a625791830ea600b4074820d862e09bc085c62d1a7503a6106802d095e1d4c8c1842b046628cc11f810b01d233bc2b38a06821700b425787532306083421582331466042c11fc28719de159c23f8aa322e23a6c504823f0c4218545904a33a01e0b847674233841a10ac2b38232940f1a54325841310261f8a085c4af041a10ac016831b23060a1c677856705461c84085841307d6192c6e6868c82171c841ca87e31026192c24c868d021602a23f1d1f723e611647c842a39d56188430a8c511ac22c8413a80651ec908ce78888fa841b12bc119929919de295c8c1828714ea1d4c0168f1125ae083474d83db21461ea4503837713e10836061801725ae1fdc1ab92990ea6460c14383c90d9a0f5c34586f9114e1a7c3f186370afa17544f48431041a122411b8a228467295c2579183050e29d43a9802d0ace18ac09e8a3304422c3c32586850d16030c1ed8017118210c406180170fee06441518e510136204c18942299b2e08a479e82332239365e8a18dd9220d2fd602390f29693011c20c4a75895e1d4c0168f1107c20f7493c87f70d161a2445386b70d76030c3c5801714ea4a6476b86369523) (ReplayFast.packedGroup 6 0x30402c86cd0092065c03a827303ea07b46c68317175a35640548e9905920d1c06e44699b1a07b489f8914859309cc02483170d9a065c0f68d8d005a016403a84e703ea03045d680a91d320d1c164826d0c5a11a469686be894b13641bb814508db11b44e88c2d15e6331c13a815b202911a601680c1068e016402482730f02065c03a84e7024a16c418b86cd03da36340fa8bad01523a64164826d0c5a422434289c71ab20a1c113813d0ce616941e4875f032207041a884a48593095448a85f90d2509ce02c8049005a030413985010af638ac36f82c884e703040cb8edf009200b42bd8273024a1ad435c84e5253242242348dcf113d11a634286370c0e1ee42dc42738092030402c802d0236065c09e86cd09f206f423483db1d322b020e0c92f04e60702234cf2d00ae10c4183865b1dbe157c02b857b11fa4224343868b049a0f7c69283d7049e294c110806f08d205d430a834d1429065e024802d018201643669153066a06f40cb84fd0a020b2471584171b1a0c5c1f88e990d7d07a67898f651dce3dcc0f48efc89df37c40a287a08593192c4de4197818201640168113066a454c3668197024a4a6435a86b918823a8c0e3825509ce2ebc27741978092144418b856d032e1a4c3fd824c832f030401680490a22363402c81bd062e3a6484487810b6205a4089813903da0a1c2b6822706960f243428255032d07a60c78696832f01e402b86730b4a12941ca8e59009e064425186571bfe08cc16481e901c2065c37e87090ed6122c17d8f6a832f064c0cb8eea894b15e42519013079a12947704579860215de2448ce486030c0426cccc3003204cc16484cb01da0bec2c984d88997390c7b74301828a1cd4180844d2076054c8264301a082054c828410b8912338a024c059021601d401680c106020124280857b099607b45d68c111ab202ac32883ed0f16002c8388e9907ae0aa2265c5010af61b3492184ca821700b4180811300b203040248501253215ec085851103da15b44c282010f16194420790cb24ca168a2b6c2171e05144602c85039c263c0a180c02d018201640de8301024a140c03a84e7024a4a642bd86b50f16140c23e863b0ca20e4c6084503824a4a6435c86b5068e044c08d86cd1882071c4068baf021613be73985571255093e127837317a111f64c182010f16194453a849886030c0401680c100b206f423e44b7a58e3d2223ec57b049a0e5424c86510f1618a41004301805a030402c81bd0af6157c085813d09f20d1c089811b07921b3431d86330132089c0f6839304be2eb46ac8bf307c20f6c18085b1250a3a6437c83fd1092194423b92e301ae01e415f8657046635f40f4847d086a3db433c8fa288fb3dac33c8f9683d337fc7da8f7119e63bec25b80df0e0d06f69cf938c821718ec12a8f028183016401680c10ea649e435b833700ea35640f4810b0a020fac281878b0e421a2c606410b818249e435b802d03d2036c02c8753066e0a1c35e813d037a4a6421786af0dee042c73986950d1a0c5c23f87fb047615e4482410b81821d4c02c9279066e0a1c0f481bd25321af4016842f0dee01d46ac847d062e042a23ec4450c6e10942f888370d2108862448a22837b00b408d92790d6e036c05883370ea601d46ac83e30d761af409e84ef07920cfc2b484ff0db63fcc21592970d5a088434583db11820ff423280e3037a195c0b389f713fe198450141e9805a030493c833700b21d4c03a8d590d6e07a4281840f0ca21e2a1dccb11157a2b5458d8b0908fa262a0f4c059018249e419b828703d24a643578445072a0ee4288826b0fc617f479b8d5f08a637c2288c0c103d24a6401686af24f21af47e28753077211141ca811b00b202c409e8633013217d413288fb07ae1a7c206c48917a90ee631d89831e6d07a601680c124f20cdc08d80590ea60a1c35b813d07921b3419f856909fe1b6c21586f903d2089c60d8a2b04b2194424c815d072a064432b8035040e0a0c1eb8d511efa10d47bd428392620a0c38b41e9818249e401680590d9a1adc27f86f9077219420dec1910cae00d46ff822b037a00bc0f4874d0e9e15b42bb838b06a224bc77d848b08190ee60609279005a046c02c86cd0d6e13fc37c83b9072a126427dcc7727190ee6060802d0ad210ac31a9279066e1d4c35e86bb0d9a1adc48f84ae8507050c0e0c9251ded030601680c1038215a414181ed0f0206d40628d5907720fac390828304aa0304316802d03da1e040da80c51ab20ee41f583ed004e04e40e085690d5e49ac79082270ce214421dcc02d050603043c081b5018a139c0e0856924d60c5c1a38d811bd90a0e060802d038215a4357835701b601647158283005a07042b480590772046c03681fb1e5a07346e742b3827223ea141c1c100b200b406085690d5e0d5c08d806d03f63c0c60686cd0d161e2c27d81ca838303046c1929901824a5c02c8f2d07be016401685010d9a315c0e084f90395070608d81fa8183030414182b30d5e2614319884d1f7238e40e042b3a5320a0e2b4828314660aca2edca7518ed0c3e7df814521290ace2b4805907c20f6c5688aac850700b402c80c10c6a140408d81fb0052227a060c059005a030494c86af056607b4141830f0bb60fa41c98f411ab1176e01680c125321abc159830f03da095478183931ab2)))) (q (q (ReplayFast.packedGroup 6 0x1b342718ac08313232c3034153824e054c2c3878b08261a2c2064153824e00b41888307062e1b34271815324d60f74560805882a7049c18d831100ea0c1c06b4047808e39b20a8c96d13d1049e1ed83e1033619cc01683c90d9a3c8493581b50bee03140c485330ad6138c606834b0ea60cd457881cb0a0213fc5f991610b8e0fdc86b8e5b0172167c796860904aa14c409381510322115c220844d2302054c8d1445794da054c73a41518032336479281510fd906261ed83e1036a03149358f21005a1b34606875322a60cd4007924b026a0d7427190af11ba0fdc74b400f86c6071c00788cf10161d7c8898754830f061c0c4827b25ca0a92229c9830401114608c894706ad113e08c840d8ad60432139c63b04e510266ea802708610e662808ec285af0b5c462434d81aa032c19043278bda3b6a180c7210e4e043608680c108b6113c22a8f8e859339cc3b6891912250a8e1518049809210ec22691cc8547470c7bd8441237d02ee05d8f0084e7104c0604239896612a47cd4229889a11048d141e782ce08a42268441234646040f391268453059c73a8a6d03ce3f7a106c9fd13f2258c4f88677073227ca086c0c1021a11442248fb2821b3e5422b91f4817f155c2a68b0280a3014426684d314a9014653e84cf149d00b6028802d022a4d1c9ba8b3f249901663a983c680a300b402880bf00b2083408c8563022a043408787ff045210ac12f88631d4508a601680bf0232158c0eec78927961ffa086c7890ffe0b6444a81af0b0a2d1c93c80291d0a1af435b86bb03ba394c086809f030a0c8424a849313ae2b2c2db420d805a045402c820d0ffe15fc0d78229064e221a114c7ff035e49e435b8e530f6a0434856420d805a02fc08c856280b3016405fd299017d05d684387e11df902fe05f8047005a04640ba82099e8210620f4c91d04dd05d6028863b005a02fc1ff8e450d5e05d4319856d027a011c1c98c11071a3f941f783f107da07a412a851683d30d5c47d863b07263f940148c11102218cc2c2860902fa1e2c32782870132372c0f48e9b04b20f5c303869f0ca62ed4602876317b907a67768b2e82eb00b406c80be824b3ee40a590fa817f00b408c8cef018200b405f80510c7618cc2b6813d088a0e5424c817d11f502fe016811919de030402886cd005a04646778357017e1be431d812503e21942092c0510c6618ec22285f504ca0c2432840bf805a046467780bf01831f8c060844b089a3ee2060cfaf08a6483a05fc051005a02fc31d825f01a50146028802d0182016402392970232158c209841916621ffc3c48dc300520fb447e8be51229030694c80c081b3046420940c1805a030408c805119de104c1ab91ba80a301440168059252e04642b181af16621e245f292ec80b300b408c856680a301448ad805901b2049428183170ada1fec349412580b2030401680510dc6046467783570f16192c09283171b1a45bc33441258fc63b7c40989e904723cda06cc051005a1b8c08c8cef1ce50166060802d00a21b8c08c8cef06ae1e2c325915b0ea649e419b8e730fc6210c67788130476016423f869280b301ac06c82a280a31114060802d0232391467583570f161a2c1ed83e1024a435c0e4811502f22c3c401805100b205d2028c673044e18b412a83cd13d2128c02881e9028a2b120bacf2d15210496060802d0ce60f2408c8753253233bc1ab878b0d161a1432580e524f218b467640e5888a18dc2ea85f5045227a4409912b1f2247e48d3820905a203949f640c1805a160c2bf8563005a03040bf8780818302fc01685830de61b34087811502fe1d7479681fb09da072a05fc753005a04f40bf88fa8177422c226907a80933df421a8f80805b00b40248c3126ea0c5454a406f809e01bc6aa80bf01763bf205fc1491ee63c4c7dd818f0f7d02ee21e8ef680df053c204405980da3c0a024c02d00b203042bd80490ea649e403a86b7066e1e2c6ac806f081e194410680490ea600b402c807524f201bc2809299018215ec35b878b066e3564207865107d61aec35e813d032e02d411d8ae50b6a185c48240b58d0a2a92037c0c1005a15ec02492790d6e1e2c139806f04d609943458303016a30f40608049005a49e4037827304ca02d41ca857b0d6e1e2c135868b0d7a04942af86bb1b7902d6037827300920994060802d0af649e435b878b04d61a2c02c811b18ed01f624c840c80df09cc01680c1009249e435e81250abe15ec35b878b00b21d4c03a813d00de0f841ed81b10b6205d4017869318f60932017c7530d9a49e435b89c70ce60f8496b92e307b60cdc14385a507921a1447683c71cb20afc0178f5900fa1294180402f817e02d405d874920261dcc01791372426466c90591bd051a48ba03eca6700fa132a0bac0c1005a012493c86bd024a01bc1f0805925ae157c2bd82c880fb08f403e406f84e600b4060804924f21af4092855f0af61adc3c5811b00b20cdc1438753027a1b3423e89c7060e1a1c34580b11d9a08ec1268617072a0f34529822111da2854037834d02e911f602c80c100921d4c01692790d7a04942af86b70af62b0c3a382c988fa0304024802d24f21af4092855f0c7509ce01680c1009249e435e857b0d6e1e2c08d875300b2065c13983db05c60f1a139c31704b2176a0cbc6cd114e42cc1ed4049805a) (q (ReplayFast.packedGroup 6 0xb4047823b07ae103431d8983082611fc40990ed02963e5211dc03d24f20f7435e802d111229cc07c89410d9a081c35d808f0c76260c23f819717ea0836409907b028a3e520cbc559151e0fac6fd40f9840e49e419b86bd007a00b4047807501f20f6c1f08197076611cc44492d714e6011c547863b130608ec7f180bf041903e607c83d7158503e693c86cd040e1af416b834d00ea1aec01e802d011e0f7444480f914e60c8402382db151e43cc00b8ff10859081e01e802d040e11f61c992790d7a0f8468f888908b7176c5394207840e0c0c02c440d8ab23fd2103c30324f200f45d683930d7a00b404783dd111229cc06b842909d900f6016803d0d6e49e4103840d255610ac8c18b2506c20d8c12a8e810be6256c034440d840e00f4016840d08ae0c443ae8b83260203c40da44578d6e49e40de8d1706921adc93c81bd0de61bc435a8f2d0666384c47e843119f61404250440d807a10340b944538de61bc400590ab1e851036103803d0d6e49e402287691836345c1c6c6b304a223f412f927b0402180c4c243498d6e49e402281f118360c5c74c8d8c82e718ec229400d80160d2474c89bf001900f601686cd007a4aac21582070ea6454c19a918321e62c947598abb06c5049e0118419081900f60b98753007a07bc0938769005a0cd48a986cd071a1d4420688cf08ae2c948c9440d80fe103222bc52d08b50e360b98753007a1da40f781270c9e00b419a86cd09c616040898719093e122a01ec02d02e60cd48a98753024e1b3401e8457071a0c5c6c680db0ad6492c1df8751001e0d8c01182550eaa0b221c6c03d02e600b4366838d188910360428498871b00f40b9875303da00b419a9153024e16045788d2d099e171a01ec173024e00f406d827906670cd464c4279866a1e0431682170af100f60b98127066a454c3a9802d0d9a00f403681fb0c760d8c6e08db6807b1d4c0ed802d21a601fc042809109320ffc538803d044725249318a8b231626ea0e2c27900e905ce01681270666088c0b9856b11120e3402286cd09964954879409b813607121c6d27909963a92111c38d06660c4418b8127044605cc6da840d008a1e547148498881b0e34111802d02e613f21c6c333062201d4111802d085220da199c22302e6139c199847d0c72164c022838d081911f623e8d1e8667049c27384fb010601fc03a80ef066513ee016822309ce05cc2ed8587008a0e3427d85db8d9a16d4022834703da304c2f685fb04d916d613785f504c9139e09381730446139c008807f010a0e3424c4593805a13f693c86bd09f9139e1118173024e1b342738587273e01141a387512279161e93c804709f718ec20644e782e61b341848db509ce49e48ba825f0819139e0938223008e44f2265c64b26321a42252d20518d63f02111c173044600440118393171218ec76a4223805a05cc2529279008a460c11144a590f600b2111c8cf0949079e8d9818882e7049c01685812376079c265833304461e54273802d04461e542c091bb0236044c27d842d119207bc0b944fb8b02133e20784ce89cf160419992790236011c267c4970932193c27d4333866601d2265c1e7024e16048dd802d09c61b341c981130446132c46e83470ebd132e93c83370c6636cc18184ce8447109c26541e7824e16048dd81e7044618e426cc7210a020932245c1cb15821f2c35f88dd0c9e0fec24b42238b0246ec01684e30d9a088c0e5863b15ca2bc408d8bf303f60cce32788b48447088c93c41e7824e16048dd81e70726304428086330499079e093839318221404089811b0a6616048dd802d09c61b3419f88c7066e0d1c199803d050e372c24581e704b209320f3c3c907b6467c762858918360f840f3819b1642262c58d8ad5074a126a245c39309c609940c48303186d049e01686cd040e1d4c8a98335024e4aac21590f3164a0d8c12a85ef096d049e0168207066a454c3a981270d9a13643af848b09ce161c73e856b21e62c9492a4587805a049c103875322a6136424584e70a5b0cd436690f3164a2c8a273c3350d9a1d7c27181130396237446490770c76444c1b185250219122e19a802d0d9a1d7c8a9875303da122c4648e7d022613ac07f856b0a59136627381270c761362273c207024e122c27345799eee0d7a245c753005a434c01e8960840f2b0c556857907b5014636d8051095201941b98d8509163dec7a582071e6912a62548243046e4412028c6db102601448e19129040e455a245c48b01d115e674f8ac28a2f06440e080e306a20882288c1910382038c0f3835113e1140e21584c701f22b0a27ec56b0186005c73e88890a5913b631984ce89cf18cc26cc24d07321c8205ecf671eaa3c5c05e8f86899f49e413583370449132e5f98c7115e112ce209824c89533cec1158f5088ff49e411d833708fd054e1a68152894b15ac8cb42738ad6251c139447d83da11ae3198db2847f051405d42238c762b920a9cf2d0859049e01686cd024e4aac94b8d8302a60cd40468b2509d6464a0a9c153062201d441b88ed24d60f720a9c127252e00b46c183e11e42088c93585f70d9a4a6429992ab047e1aec0a9846b21e508fe1ed8a691931054e1ed88890766104c01686bd068e14c44f5823e824f00b409383170622054c3a98457866a115c64c445b866a1b342b58d9488af) (ReplayFast.packedGroup 6 0xad428b8347064d014605e802f007a1b343238119013604041c980c5019e0334452807f07920cfc1eb8051055e1eca028c41300a1040601e809b07260dd4016802f0d9a02f4323882d00fe020c0408119082610ac94c90ad05760d1c19380f8813700bc01680bd023200f43668647082610ac072809b0052009c00b84e90c6a232c21384af1c9212f456181ab02c6226c1ed40bd805e02f400880230726046431d8419089d03965a381ef009502f601e809b005e1b34323811904e5026e017802d1fca07c418481090052009c2748119017901d62448ccc808f009c4d6403d80ea00bc01e804707b60f840d588ed02c61a4c01e8047005e18240728dc307b601d41f0802f035623b40b186910232104c94b8d8325320f1c17187d711120f240be809b24f23cb4219842d0a2d026e2098533067e0d1c08084790aee026c5308bbb15110406209851081cb00bc01e804707c206ac1ed807511da0f1c3eb816305c600bc1f088890ce60f2408c817f02fa251c2b591bb082611140a8817508f20d442778bd0808f00bc08a8119008e10ac2b580d184120432023c02f008e045408c810f24f200f403a802d0d9a02fc94c83e107b61d440bf817d0d5a03442c688dd0c6a3b7c28e8e8b0311034645c84990ca102fe366863b0c6601be5d88fe4808f0ce435e8075005e00b403780bf085626ac023844e817f00f403a802f005a02fc31a83e107b606ac0e888ed02c6045414440bf80de0cdc19c86bd007a00b41a380bd945609944d585f50c6500f6017803d00de02fc18b81151c5202f4215844e817b00f403a80bf062e3cb401780bd0096073403781151c5200b4366868b0f660f5c44488fb0d9a3b6c07c40bf80ea00f403789bf005e00b436680bd021e045405f81fb1c52073406092990856398476d86350312131c0d580f8818318ec22740bf805e0454087802d0d9a3f9412f8bb10856251c2b589851112241205ec347007901be08c802e807b01d4017802d0d9a046493c8b47021e1af401e8307063601bc2118427227502ee202840715dd022667e840319a501be4d58837085623b434587b2807b00bc93c86bd022a043c03a8b47023200b4366803d085601bc16b86350a060a22037c02f24f200b403a8119168e043c01e89d706060c5403784232275016602c8089162e35140688c48815f12642448cca80df00bc93c802d00ea04645a3810f007a10ac18a830313ae182494c85330d761af417586cd1586066c1eb888901ae1ecc29884bb0b120ff41ff806f1902350c3618089162e2b1c1d18c488113178c5dd8b9c80df19446e5805900de359c24d83a318c501be5968b0117762c7a02ccd3f19a2312c58c87f91a9900f635e89470ad626ac02384270c660302017c02d007a023c017805900de1da40b983110eba2e0c8ad9301077e18dc2fb8663104901be02c802f0d6e49e401e802d011e115c0de8d17071a05ca02cc02f0d6e49e435a802d007a023c02c81f102e60c443ae915b00de18dc2f8882480df22245394059807a00bc35b9279037a345c016800d24f60164017927b0d6e49e4022802d007a023c03783491c52315a037d27b0d6605cc181825f187a08042ff898480b32224094402f807a00b4017875322a601641f0808900de1b344e38335013202345928c99004e13ac1b18a7304aa085c3aa40998ab22a3c06e8dfa81130cd436689410ed202240468b2509d629cc29691928113380c547406f805e1d4c0168335007a01640378363038e454c3668e13042e31143668a8f022604a406e88c880df0f6c0168dcb07c206c43a981db066a454c04786cd026a2c941ae84e3151e072c1ff87cb012207ec71b809904450166016802f066a00f403783d700b2206c54789411c0501be017803d005a103402cc33522a61d4c366808d21e62c9400f836304a2205471183330b32226a017c03d017a02bc1ed83e1036200bc4768088805f00f436680bd138e00bc037802d1c562a3c439402f807a02bc1ed83e100de074444480bd038a00b436689c70ce6023c1e4927900b223b48b186bd0d760ce417382df12ee29cc0238a8f023e005c21686010d2200bc2d880e5028e02fa037c03d015e0f8444481b1017a071436689c7005a11f46b781f103da07d4467846908b6089c44483db079205a41e388ed08e60b9c03c80bb246e0e6403740bb807a0f840d88e37005a2a3c69040af8d9a00f405e89c7005a0c5c1888307015e01d48ea88a7106e16644af80bb11121b344e3808f1c56326435e8a7320aa11e426084290c6e185c1278813230e294a05dc03d005a02f4188807523aa20dc2cc895f11120f5c36689c7015e0c5c04792790fee1af45398479085218dc30b847f0176204c110834f239103e632b8282817b00f4016808f01f202f44a081f11dbe18ec4c18101049622240a984130419054e2ac81970e410406016803d011e03e405e81f10c7607dc4a086cd055e1e5c8ea878b0b660c0205ec03d017a01d407c802d068e011408086cd03f632640e6887c820301141f08889005a023c0f688cf08b611aa05ec0bd01f20d1c03a803d005a023c31d8c991af2054c26c40bd80ea03e49e5825f060600f45d68227008a26fc016808f0792222406b859912be047c013810108324ed41268429130a08fc05e40f9807a49e407c894107b200f407c8941040e))) (q (ReplayFast.packedGroup 6 0xf0409d85252556017c151412980020f0401e87f1036e1b3493c8113023613e428084ff0d6e0cdc42e81d71b0615a4094863d272a032468a813702d2017c0b982250fe204cc0b183f30476279c4dd89d91352262c1aa89d0847708843fe823a844330b45ea8cc70e7231b20b1c163044210d411dc8011fed088686d814320c505ce42e862d084e05460928133087e112c8df4133a0ce050c86f4129a4f2360c28083370d7613fc27c811b000204a46da80a904de099406488e6825315a41e087f1036e345402f8233040d00f6099863d025207b40fa8d5904a609849ca80011d76032c0ed86cd068e009c09b83c108a625fc6e581b70ebe44c42cf81510442049401e823a826704a41a3800103da07d40b9880d03b625fc6e583c10fe206dc099820704433ca462d81bd031716f40d8413380020f043668bf30d7e084c15289d711bd04a600083c10fe206dc366927902361af435b83371ab2075c094820d0c7a03dc0648ebb02660894003815da53218ca099d3950002372411a86af1d360f3c5754129a4f20cdc0898d5902361404110863d026e04a202fc1b700be3b62094d3950d6e1b3435e81d702ba000475d80f7066e1aec11f8079078206dc0c58ebb019603241138225000e18cc2ad8df3079a0ff42328133078206dc76c8c5b02520a641a7814304961954603424b9e0a433c14690c6847f08d425a413382662e9411dd06b0286438a11ac28904b6452a110d279066e08846ac42338a4a10241fe422381920892110c00124f222242808337023606dc110826504460424112855b01aa0f3407c42238b6a03e2110c0011112140419b811b036e03e411081090ab60f3406a911a844314040db80f9084a109c2cf85690c5e08461e08f2b040e04ac5d2861b1e51083644488fa8413275c24c879501f107de1e0812b03ee081e103814b02863bca103d01f028a3c7a0fbcf290c36464449c8daf196107a60f882bd0c5a3b2a0eec6cd0c7a4e5407b80c9003107466c1856a838f41a40a190e0838b186c3078bff06de328a0decc5b0c1e3ca20d8c6c3264106a6130842a832f140407c4179804e04ec8424173884235620b1ccc913520dbc4e44153864643220a8c1370b3e3b120a3c97f036e1abc74d83cf15b20ee44228ae2826704cc0a1829920ae41bc83383d111023882099d0d121ce19e486f4129974a08d45e08bf117da1f3c5f14125a0da050c87241098c6607a4003410191662b7c6b640e39aee38046b2403d807a2e92069c0bd001503462448c2d13a232f439e8cc6818311b42448131198902f6333800504be097410040b58caa357204dc8cf042235fc8a5407799fe222c694405f93da2ecc67483b1012500f601e804d0c162ba2026cd330b16347201ecd4b0c16350a017cd571a7a162c691402d89ba37f200cd0f90569003e83d843521050006000934707c218fc000c02d005e00f400081af112a15fc3ff8789077e221c07980bc800300b401e802f02320cd48a987530002014494c842b001e097c00c8311035238a41b1852518ad006601e8753005a00bc08c800100a210ac007810f22a6097c3798635003207bc156804d24ca21b49708e82809b109c62b882f07da3ad200cc34d1e5a01b497a88fc801f345c0be83e0800300bc01e80010136043c3a98119066a454c3668751001e008401181fb1b0609e42b588c90889003e000803d005a0cd48a987530d9a003c94c8d8300da2b0428f8362801f00f401680011036454c19a802f02321b343a88753128e15ac00c800f00da2b041b18dc10c2e04948b58fb923ee05fc11b91bb1025003e01e83bf005a0cd48a987530d9a1e0418b827903da15e4908800e803300b401e8001005e0cd48a987530d9a00640fd806d158218dc0e683630a4e02d46d5878b0d12034a00cc02f007a04642b59153066a1b343a88fe50ebe1112000c03d0ea6076c016802f02320cd48a986cd00021da43a8804d010a39340609299085614cc31a805f0d9a0cd4193808500fe00642f788f71cc2136c244890b121223fc27a89068033033c066808500fe020c1af836301c6387429183d7003208cc498866d120624242d38cc280bf215c4328869134e216a026c03d22a60cd4016802f02321b3400087510ed2043c0728bbf0ebe18d42158100800300f4016802f02320cd48a987530d9a1d44000802100fe02140fd8499009a10ac12f83e102fe194437c404d8ea2033c011856b088a034412a85d906c5000601e9153066a00b401781190d9a1d44087875300022b0403686b906c6398429392990201000601e9153066a00b401781190d9a1d440878753069605bc2838fe521a60f8c3af88b90392040436d92990856206c12f8255077e0f841b1813f035605fc0bc86f9076e148c32884a30906199c11383c9067e0e2c3bf877d0e0228c438a879926160004084804d02660c4c1f283e6809b01dc026805f00c2025c418843b0582400c7eb819326bd0426084813302be3da2084c05f00c2025c802843b1ffd00062388000820315ac05f82c8807b00bc0ee803c817b035c2cc884a807b00b4017803d0d6e49e437986f10d6a2b0c444817d001a3f74250840880a315ac228403d805e00f4028809ba2fa435a028c03d005e00b436680bd02324a6421586470826026c041807f010a031406680cf07260dd441688a500a2) (q (ReplayFast.packedGroup 6 0x49ec60b41739e52316c3619261014905c6137891d04d505467948c5b1e4e06f405240c398a22fe46b0832f018504ce8e2813322f5053e07b81419c161fac6b64133880203dc57d81298806101c66b40f7880a101c65e40c398a20e5c59040b181622c0a03ed0df02963e0203ac7e90d19019e1d883a9139100660d0819f1925003e457853e801b000400c863d268e019c1e2800f001a030c13086e300f900360068019268e3fd4007c0190c7a000403380750186094c13080cb078a032407b9347001a222403e808f13ae3ce40a08e9d001d043621a91c8821710fc21c91c2801f0f343378151037a316c43f8c4d0286003a03ec88915ba01f43f88e7a80fb04cc092844b20c2050c86c4075803218f400693470ab215ec3e9405f849a0ff446586328033006400080c5036620b447d80190046033c008801f000203140d9811f001a15641e58501105a03e200cc0010d9a01d402f807d1d8207c4061803f11121adc35e88fb122e45e441e801881a30ce409b407d80ea3ce402f800d169201f40478dc91e720f7c5a484448183475c8bd864123cd02c66848397186901f600080751e72017c08684450162245c4448a2d00f902c602f820c80fb000448b83c125ae114c8bc86cd0c6648f42f681290161017e03a8001001a14cc02f8ec103e21adc06187f7002e00fc03e819b122e16cc444889d25ea1fc4068808f13ae10ac1ef860907820304151407d9d821adc29980010782003403e808f13ae10ac09e89410c12081c060cf2918b603042de87ab11d226ba03ecec10d6e07a4000800d128214cc03e83c11112081a03ecf291cf6187c03e89b90f5614244d7407d8f0622bc123405f80be01d403e8ae1230600048bc800d13ae089448b83c125ae114c366810b138e126491e8d2d04ca04a60fa90f28217000400689d7122e023c1e6888912fe0f0415181c11e52316c0de8665028a02946d38f2680fb017c03a92d700020f0403e87f11cf62b84084c49924f60a8a03ec05f00ea000448b92d71112066c29984130fe21e8c068405f801a01f44eb808f027a01d400083c1040e372c000897f0a663ca40de805e81833ca462d81bd014a372c79340a58b7a172c91c840718462f1c1da8c6680fb01d44448533000225fc1e082071b963ca473d861f0f0501d6000800d0d9a15ec03e8ec103e2225c35e86b70d760cdc08d8d5900ea10bc02a8e6d232e04f494c8109014a0bfc1dd801905d61c8412c86070ca61c843048dcb078204a47948e7b19f2155c36e869f103a0e443868845187e2f4a052c00d00fa01d476086bd023615ec2178e6d232e410a03ac07d1d821adc000800d0af615642af8501027a01d448b889d22c61fc43d184890442274203ec07d001a15ec00081130236042c21780a5082e0fac0608917029e391a0b5c3c102c739ec0a3c14720d205147c1414f91120f0404787f11cf604a609481478292053c7794129a3ba3e0c22091ce82171af44fa40c180fa0832052c40f181d01f6006855f0ab200041e081130a0204f4052917902d64b5c3f882851cf61fc4151839500fa1264060810a81630f0413782650c66073c2fa82a31db2195c0b340a5801a01d62af855900021fc41e0813d1cf6081a01ec5b713d62b2a006c001001a0314387863d105a06dc103883911e5003600087f1001a3b040f886bd0d6e077401e8075253202c203ac00d03e200f4061803f1d821adc35e81dd03d202943fb80011b9606dc299856b13ae222407c879503ee18241e0820709123ca44d7805f9052091a01ec00d1d821adc0f886bd03ba07a419b8001036e046c6ac803d25320cdc0848ddd02f100f60068ec1066e356435b81f10d7a07740f4811b0a0213fc01e855b1d8200040db8339027603e42ce86b703e2017c108862f079a22744db405f836e0f041038f290d86372c07c83f3227a12242ce89af1e5608445d28609245618bc1328c5b05d61c2c3c887f3100e134c5598074807b3b0419b86bb0d6e1af40f88001036e15a4084889d084e08cc07c400d801a00f400083c10fe206dc02f863d007225d407b80c304c2094c094909f128e0f3c34f8bc282531fc475d842b128e19d46be40b1928e0f040db8e7b1f06052c870405f800206dc106403d801a15ac01e80390352030a01ec00d2306158c00083c1036e222401e81f5023e233c013841900be36d405480cb1b3a22fc07c85db251d017e36680010ad6047c0db816321e6275c947403d800215ac44481b70fee030c01f820903a215ac299897f036e03e423c8dcb0782081c2448f291db207dc304862f1052316c65d828f197100360068001036e044c01e935d016100f608d8113000200f4006909f07821fc40db86cd025207b41a38851101a015409b805f11f604cc31e924104c2032c349812508a62c7422a843f02ae473a094c11b000200f4006909f1b960f04366927902521af435b885d0c7a03dc0eb8055028e044c09b86bd1bf104a60898001036e02c609b88fa801b04a40f681f51ab2009c01e8001036e140427f800d26ba02c43258137092e49ec07c41638782084c7ea82a9053a05c44e5400d82520d1c0f681f51ab2009c4068001078200f43f886cd001a18f4920826104a6032c3498453163a2fcc8058f08801b14041a38027000206dc366816301f20fcc1fb800d0d7d058e28084ff1a2a) (ReplayFast.packedGroup 6 0x1647948609005202b40238119048e101c05240ad83e22ee2052cf290d86316c6e58ed9040a177403e86c30a160a3c1b8407d9b9626742854047806e011c8a5800d00021fc41e089d71cf604644a285611afa35a430d91e4808f01640068001006e1fc41e0862f1cf6011c11d83eb084e393408c89450ac2163c6b480c1238a101c68440478002003401b80590fe218bc73d83c10d9a01f408c83ed07de002c323858f1afa011c4a28561018247742698d4e808f18bc023407d802e009c01182a304b6062202cc0a5015a0fac02c800d023200041e0823b00160fd4014803700fa02bc0f880e8815f0f0414380af02ba05fe65a8d6682bb186c3078cdd2322351c26691c2815f47248f48a150112101c125407d800206f403e40a5815a0fac006811900020f0421387f113ae25142b0825c80b3003405683eb023209e4304800107820fd4319805900fa029411d800b03e2077408c92990a66158c2928d2b1a06222c3e1870d1aba081c0be8489015e33544c38cd2814b000400680ad07ea0fac08c8609006e08ec13c863300b20f0400581f103ba4a6403e85630a4a029205dcf89028a41ba052c3c10466092c2038f7b028a418203ec2470a9a029202cc00d015a046413c815d001a02b411d83eb023209e4000865100520a1c30483c10016107436685330f761d7c37c832902e6016202ec99d06e219545674059878204640d48dcb02fe01645668d671a86142c26985df00fa017423040599b9602ec8e191c700b2169c86c40bb880e308c20280bb072e32e20b9cdcb1db230840b9427987d600041e084270c5e25142b087f104bb39ec49e91dc82a3091c1208539057902b600680d902a202b401b800d0002046413c825d0dc60f04299810b037a029213cc5c30bfd097600087f1234239ec01483c1041a3b041438e6722fd054600680d9015a083493c815104c21112106c6bd17950546006803702a214cc08c86090002009c1e080a505460984198815682a318bc2e1820c81d307740b840ad801a0fb408c83f9015a3b040f886b703ba09e42b18444815b00341f6811907f200a400083c1050e02b40bc9197027a0972056c0ad006e0fec074800d07da04641fc8001004e0f040a88157054502b600683ed07f600dc00087f11cf60f0405691a123a6478421a91ca841b0364056410d9e52091c62d82410d8616f426e86d50a0a219a085c10d021646fc22591cc82a3372c76c8c2102a105e68cb8cea814b3ca41238c5b080e34bc05241578c7a158c7378dc481d318bc2ff40ad8bfe0464303825b231900de00083c1001a05e411d800b006e16146eb8fe50232256400087f10782199c21389d71cf6083201bc00d02f208ec00083c1006e3f9401080830022007c41687d91bae1bdc41987f1055e275c4aa8935121a224c478835511b100de00681790476046401b8d8300520b847a280010fe239ec01482e107d6005c26083c1025247048bb820d084e2c7433880ad05b6470c7fb919d090e0a44579403782f200a43ec80010782003411d800b006e130436689d7053248ec31e875f068e099201bc29302f200a43ec8017006e07c40034037852600340bc811900521f641fa801700020f0411d800b0d9a15ac4a38007060200dc21080e9068e055a149d12d02f108ee04283f31fc905e600083c1001a08ec0bc800b12b20a4a152d1cf23ba10fc8f24293854a275c333428d9b960a4c28786fb05190a9600083c102f2002c006823b0b0a230c3f886671d7639ec1528495001a08ec2c280011bae06e47f28185004e4aea152c00d023200046eb81b91fca009c2e18e49026e15944a281c682f308ec0bc8d83001a000411d87f1023239ec0bc864b078215ac4a38e95118505e60068001010a3f943f88027097a19b43338ebb05ca0b24152862f02f10a9600083c11cf60a9446142c9a576124c0dc90ac854b1adc747821304c249e211dc00d04760a94160d09f0232074215ecf29048e316c12084dd0b7a0aee2e884f0855f3f9493280cd0ce10ab683581451f090a9611d842b047618bc33342998192032c337428382320ff40948fe50122472211dc23b1d821af40f8829900020f04141800b001a077408c85ea84770004006829907820a0c00581190d9a251c2098445047618f493c80c9021e1af482a813704b90a7616d83228533003408c856a85070a0c00680851fca00a41708f450cce275c141800d010a3f9476086b707da07c408c83f90ad607742224283801a02147f283ed023200a400083c1050e0a0c139c13d0ac609ca144cacd05260dc44d38288851b248c5ef41a98d8606a2144c96912590a0e006808504f23f9211dc44504c208ea13cc3f9081109ce675825d8002111411d9395268e098c12d8261079e1a7c74d8ab4821b477c08691d0849f363c6a0424b9a1e2fa4685404d809a352a11fc3ab131508ee11f8443047647d421e91ee847f3fac43c91f3087e47b211dc449086e4802074c98508263fac90791f722d61e542428f1901d108ce7c491cb089a4782110c26311a21272108c633130a417a106c561128a167401791e284133ca473d82470382187c20384f70f861aac2ee881f0dba1a6c2e5412981ee04a468041f783b607a2061c7f11cf6030a0f4c6c310563804931871d080e26320e0ce7b0a96091a0d4c6c51cbe2bec67e41798b86))))) (q (q (q (ReplayFast.packedGroup 6 0x9c09d8023040e051c2d881ad08ee1312018c033001a15fc03e808f00b20464013813b005200dc6e5800107820ca41a3842b0c1200c4056858f2576027c0a980d5057e0f342d1803d0332013c333816f040e0ab40be80790212025c1f690130006051402490650ae2405a001cf7f1de63c2c7c08edd01fa000a024c061028a511405984a6807b091c7948c5b04821b148664031806601f42159299001a1adc72983470d760ca435e857f011e016408c80270276000401b8413007a0124328817d051648ac13282a70826199c00083c102de0a8c11d8233049602240188145206102262098f5b1efe3dec3208407011100c60188061028a41948258fc902b240e203ec0370cce00043f883c11cf6084202fd06d024a05149a38f8680bb091c794840702a1016631e93470fa501266e5810c808f05c400382230c7900de00089d7001a017401b800d00920464023813d00020f044eb86cd0fe239ec02f841d07ea39dc67785672226016202fc00113ae00343f88e7b00ba046402383c119de159c152405d801a012408c804724f204f400089d704c2159c3f8816a809301244eb800d0002017401bcfe5019e03343f8866d006d017600b80230672011c09d8049066e00cc4eb800d000204641a3805f084a33bc2b380070fb208540d6805d044223ea02fc049095a003475d8337068e18f408c80011d7609bc14e80ad096501761e083cf07823d340e38e7b1e52186471840498c5e0ce400083c1008e003409d80490bea0464677856700b31a7c3f88c0a80930ce4023813b000218bc35d83c1001a04642b380490c0e096c3f88162809318bc023800d0232159c19c813b00020f043f88ebb1cf618f40a34047806600340478001008e49e40f681f5021e012402e80591fc901760118427013501260068047021e49e40fa8033011e0004130804900b31fc44b04049878202fc3f88e7b0425011e0068033008e0cdc047800100923f9402c80c50c7a1cc43ec87f1006d012635e80470672452c213900b05ca30da023c0010066023c304800d0232011c7f287f112aa246c4a4854d1775011e02480010066023c0068119066e1aec1948023002e109c11a8fa1008e2ee440887f11cf635ec6328397166d011e04784130782011a024c033001a17c402c80170046023c19c86b70d7a046402480d114e6230c95d90ad272a1254249805e80b30cdc35e857f1fca004403f882d14e621b2024c413041a12f43d1404784120a8a01bc091010a020c1e089551cf62852019c00d000200cc7f28011006e375c37b87f1106616148118091010a008420a80470092360c4eb8173015d012600680331fca00048118dd70b0a1bdc4198083002200dc3f88047019e031420a8091019a021401083c10c6218bc0b98323085a08940ab863d0091011e4aa8935121a24fc246891a8067011c01980591d823d143ef862280b300040068033058200dc02387f11b9601641ff83eb07e217fc08c88111ad235d42de860f014a210202cc029050e00043f883c10232360c73d8d6900b2452c68884071aea183c8e44059928a15848e280b522f5011e0198001001a1824318862d00b21fc46e5804707fe04644088d691aea08140529260808f00cc03e864b001a00a402c8001006e0a1c3f880470c6218b430483c1023235a40608d11080e25c41f991bf054601742f2825b229103068e5917f016b101c0ae407d80520034019805900020a1c023863101b201f2052cc21166d025e8e991e108823e2203ec7f1078204646b480f71cce45da02ecacf107635b202cc62d1241011e00086310c5a182473d8c5b1e5204640e0824717de4a9a019c029006e00040068059008e02b42c7803300ba0ffc08c83eb07de025c05280b500fa186c3078d72814b0f048f4917f018205fa04bcc5b1e52183c052405d806e01640068033008e017404b40b5816a359a04bc001078200a405681190b1e06a46e58097159a359c6a18d030e16134c2a28807104e02d48bf868107aa2b4a04bc119005202b42c780010782025c1258407239245dc060c60f0c362c9c6b5409780020f040e291e880bb003408c803700b200a40568033008e000479486c3048e316c6e58407037a47ec102805d24c100ce02c800d005202b42c780471b9600041e08609018204640d48137006e01640068029015a03a402383ef07d604640608609000200cc03ecdcb00ba092c414853302f100ce1ff8609005202b400083c10b1e45fc01981db0ba61f9c40385dd04c23e241f591d30352110433e807c80670fb4005848302de0cfc1139125037e230c24a8ffb23c203840198097052a04ba0aecd09175230d2074c00d023203043048059005202b42c780471b9600041e081a901d204de5668d671a86142c38684d30cfa02d605a8d6281d303a4006823b006e016401480ad0182163c241800107c60f040ae91cb22ee470432082cd096211c43d693c7083a39dc01386cd0ebe0d1c89181bf0f9209f48ce829504c63fdc7bd813702fa24e20aec00d00b204640608029015a163c0008407078206a414640e980020f0406080e9041a49e413082a282af472c8df9177238246748a486410bca22dc65040e9801a016408c80c1005202b42c7800107820fe40ab80e90545055e00083c1001a046413940e9804e008c014800d02ae3f4a060c001001a) (q (ReplayFast.packedGroup 6 0x199c2c7834b006e089c19f825504be0d8c1af85251cd20f0c0dc82bf00c60644030806f00a60e2c3be870126161dbc0a5815f05f63d8c33c8f6880f3360c8ba83ed13aa034a03ac0ad000601d404d804080eb0104955805680df01841ea806280af010402b8003066a1d4c087808880af000c03a806f00ad01d6059804080df010400192990abe02fa02bc0410ac601e402b86e280c339d41148de68083000c02080190c961d4c19a8001013201d4957835e8083000401b804100061d4c0ed8769102202946e88061130a20ac071871d020231446ad8b211ac20bbc2374041823201bc02080ad00060cd400c864b00022c9403c8361255e02ba020c06f006e258400180190ed2010204cc25104aa2a8a04bc1db036101be05681db006e4684333800100061da44bf89850c663b446e8882b0e3a35a44c2810101c5019e1e183608033019c94c800100060cd400c875300ce1da408c810f0112023c0ed85330512372c037842a80fb094c03e924c80df076c30481e900de1b14681406f8e161f74037406780061da400c875303b6046401b80010252029403340478826251c2b58046811310ac12a8e0c8033000c3b48ebf003202c419a86cd00f21d4c0468b2504a609445be8e9906c101e600183350111006605892ab000602c46e580010ed225fc19a80370d9a3afc6b486c30132006403c80b50b7a183c04b40b598b2278c3898d308163000c05880b5017f026c3a940b5800602c4059c3350226383470a80ac8163000401b80030ed225fc6b480a99b9633a48d78d7480cf372c6b486c300cd026e19a8b251c2a0d8a04bc6c30a1a142c32185dd139e333c4e88c2d0346331a033d261028100660db8067003101866578c9d00c23292049cb2f10762c8200ccaeb139231b400c8092806f00dc3b48002806f0004134803680a31b7440b87e70ba6387c3d382ce806f000c19a80970002026c01b80510082008401180cf0b8e367457840418226046c2c08119066a000461c840f1a2a1d4c054804104aa01f6734835e80a3000404b800306fe026c01b807d00a20e7c36d824f025a364203ec64b066a000403e927911de04540598075249a4abc100825506bd01f62be864b000201f402e8f39156d014600180970136192c1bf83350db602c493c81d1118601441308ec8816300dc04b809b0c96000c0e8807d0d9a1bcc622407d9e7233d484c84a1007e047a02bc2550ea500de04b809b00fa04642c0864b000202d40598037023601740588056816b026c001807d02321b6c00081b70ad202d4008801f018a493415940b5866a044c05a80bb841e383205ac11b1666356203eccf1012e026c3258003066a1b6c000856700fa022c6cc8db111aa341c93c82551cf101f60018001066a49e40ed837f13321b7440b80b5159a01f205ac9990dba205c3c287e711660e1c29a40b386321c8a058c0a901e61c8a04dc003066a000436680b1023225fc04d80990aae02ca04cca8f1b76026445e800a8167372c1bf80010d824a8c3678ce1194e37ac6a5409b8aae000c05881191b9600044bf837f013502c60008003015a076c2ab8dcb06fe0a24951869b0d9e06c464b40af84a2095434740ad8ea6000a04fc2530255025e2ab80968137026c9514097800209a4001833524f2076c1bf8001012e2b3463492a30d9e325a04bc0970d361a643678acf0361025e36e8823102e1f9c04b409b870e26d204bc99d159a2b7c5674089964a0d8a03ec37f0d821c2c37586e7115e30ca03cc1a7033e2772037ccd91a861d9c64f406780ce2bac033823e803300644e440639262240422690f080c332ac1478aea80bf0ea4404405d8a0233d202cd0791dfe10ec8404049974a485a023c93d025247ca01ec7fb0d1900de0d985b8806716ec0d8400d81920b12001c00d000200cc36680030782011c01b89c70116002c7f28d8307da04642b38a80806f00040068003006e07c40e480471b060f043f88e7b023200f2023c001001a00cc36680030fe2023c73d83c1008e192c4e3808b0016084c7f28477272a0a02023c0010066023c01b800d00061fc473d811903e207240fa81db0782104c094917702ba0d1c087804702522044061814f0fda1aac2a684f6808f3a34366862d23920244037403780020f0400680330d9a000c3f8927902321af435b8911138e360c0eb8e7b006e00f6209856719de04ca01bc00d0066000c93c86b70232360c40880010d9a1fc473d89c71c7a244419486bd0782102406180b124f21af436686b703ae360c19b86bb022a046400087f10ce6089c2098407224645dc8e08037008e1a1434591c30182018c8ce40378c5a0a0c8e4842701223f92018cf4d029205348154003801a00cc0018fe50022046406780c51b9600043f883c1006e10b431e803d011e106401882a2807b20b433383c11cf6468405d40319e52316c307805d083600f2001c03300fa023c00083c1006e00342bf811900b200c4760927903b601741098e530ca20124371800304760fac3db849902fa16da001c027257604ec1e0816f00be081c0be85b1055a042c1f6800308b2111c8e6404980020f04019800d0afe01f40478059006e00c408c927903b6017410986cd0ebe0034019807d006200041e0857f011e016401b8ec1023249e40ed805d0426394c328825f00520a1c333825505d2) (ReplayFast.packedGroup 6 0xdfc46d84e9024e3ac406b84231a4e4c646c3412783b61b6c4a38003024d05a60d680090c9a05a480793b712a505a60d6800917061d74316864d0ce60c24113828b069607ac12a826114963a148ff830505ea0bf49919369204e0bda093c0c72002205c5d581258fce0492004c1ad01fa000c1bf86db0c66085c00489470ad602c4327812712a607cc130835702d204d446d84e9084e349c98c818882d307ac319821706c63c3c358816882d704d408e4009835a1b6c31980fd0d96138c0768003001204ce1c088b081db085c184895304ca1bc41ed93951b6e3a1415a400981fa06b427186db0c66085c2ea8309044e0d2c0f581f304c205ac09a88cb11b6109c099931902fa00241a9830505ea4aec13d894f070a0b8411c80ed26d2064c3a0417d8d9612041ed416b83d61b2c319821706c63c3c35b8169867a18cc0f988db01a6109c98c81328203189423140fd82d207140b4817d014e193c36d80fd061232b41cd81eb020218cc7428b8282033a140e340fd8aae05a40be81c10db615a41ab800306fe05ac8da8e0f080e0724316830d01fa040488886dd0b7a076c86a41c980060dfc71a883f102e1b749c8869d1b4505f60b4817d038b40f40d6417d80060dfc05881c5061205a40e4875d170647fc0be9300839305a40e283090db6155c001837f0c66085c08888031c1a270439b83ff0392205c3f385d303b60f620e4c381179d071636d80031eae05ac74984d68383098c130911082d3000c36d81ad038207140b48120838f085c7f38e4f027105a6327821712a6098405d80750baa0c24113834b0d96071c3cb81bb02d200144a78fd506a60c1417a8e85214a03b41de93690e82064c1c241c78b02193c10b89530ad222d402a821703e6216473141c58c9e000c36d86331706361c3fd812102f3193c6c388a906120f24113828b144a05a4980894f163a06cc9ca81a526b63f541a98385060a0bd40c9817883830dfc00185570379051e4068146837b015c0ed9001133606f470f41bfa4a20f820dec6d1136506ce12a93b7201d06b600181a98db633020d1cc3d0931049e0088126833f000c058c381016104a60be8128833b020c91a416b870e05aa05dc025067602ea0ccc82b0d4e06c20c8c275053d05fe0be849882f7169c33d417985863f820a9c19d02a503a6375904e81c3038407492ba82e716f40964157971a055c269904882e3361c45040198d861c2c4108b4503ca00620acc6ef116502ce2ab900080eb18b48ad405782b2015c62e80750ea6015c59a815900ae1b6c0598f5682d70e045ab40b380ea155c1bf80b282b31d4c03ac05700ea015c36d800306d102d64ca83a5168102b6922900080af02b402b87531c4d015e0568057029102b6056800302b102b605680b5000615541c08b8c82af15445c640b5816a2eac05a800313420e945a64153858e4bda05ac61f070202d20a8c1e5200102d60018b690167211434c86dd2412205a058cb8d16ee14545b440af9b264002056c1530ea6389c05681530db6058c1c080b102a60dfc3a986c10166055c3b08819015d02ce0a9875301620dfc5c98b6916fe05443b040b182a61d4c0ac81530ea60574056816b131202cc05a8509016105ae0a9875302ba0dfc1c08557001e2dda056c1530ea602b471340bf8712150c50840b1870202c2056c15306fe1d4c18b815f015a02fc0acc381172502fe1c0855713322da45bf8125172e101420f87e50fda16f42ca865f0bd223ac22f40ad82a60dfc3a9815902be057406c80bf07022dbc0568b62817f0dfc6e58381017e2ddc5b48ab9172d02fe05f854f235e2d820b1c30903762eb40b1872f04c9058e184827f249a0ad400a8e8482bf0c5c31690a082bb15645de4159862e193480781bb175a3064742415795420ec44cb40af815e26820a9c00119b50546202873e829f015c66d414987120db20a3d0a70dfe10ba0a0c00326e904de013909881ab171406a405589ca0152099cfa10c7504be03e817a825b1ba41e9412b8c364452094c255245504965b49239172d046e59582b11c7904363ae8b8324d603c43eb410b96ca102c5b840ad8a96100c0564109826a13ac6fc4101870e2d6a056c6c1015a205c36e86991bd102b63c280ac81fb1b44367837b136903de71c8dbb098903a67788b2a81cf2e6c1d08c5e81c72e7c1d08c6281c306bc2bf880e81bb0e2450540d992f6223c1d7897c81ab0cec0ec40d3982600ac35e84270a6101ae05c81cf050e0a1403581d703aa035488583670a4e14ea064c4e3214e0322068d0a909c61564064cfef1d6e0472063c8831e39030e18480048183487c4cb40bf8a9e2dc205ac54f016702cc1d783ad130102ce54f83b1132902c64c983b1075e2a72057c6ed23520ebc55840ada3fa1c2a052c003070e0e2452440578002015a04dc0831bae1bdc2a3406f81ba01ba04cc08300fe031406688f88113008401185c680fb000c366870280f3291c03ac3871d5101be0e580e680c31e9c62a40578712000c510405389be298a020c4e10ab900de93c81ef1ab1006637486eb1591000e00183350032085c01b835f00021c3c00c83350d9a000410b835f06c622f45df8135018d00de00c856d000500660209299008210ac366804100ae01d408c8001003216140478dd71fca000c19a875300f2005c03e8d830ed2))) (q (ReplayFast.packedGroup 6 0x275c299815d032206640958b7e83330de4643840709ba223461240c7800606440638e18832b03fc00181952532157c0b5419581fe05ce0018e190006360c36181730dd2064426986d31b16321a0c8cb9f06f232c20b9ce11191d05c6001816b96ee0de463e415d972e0de4653415987fe00620abc4051c2e48e20a8c055022e21aa07fc0031981034619e80ff01a1053600990a70d7a3832063c407018d010636a8040828f07940ac413789ba14dc6d240b5936202d2099c19516960ebc4dd41079b722abc1d18b4a81f700ac069842703cd03d620380f50c1e006207acd491c76101c2a280dc81bf18b41f440bf817e261a063c6c3018e143441586ab0e3a3684352861b0b9503763c786a10d460aea064c5bd0d86172c85d87ed0d46309a063c6a10d46368430d91aa817f201424740bd83ca0a82059c405196d012610b800307d2012413240ad8c9602b458e8170815b192c06b8fc30085029633389850c66468490a809da43a2e9c6a94093865a05ca024c60903b638040578b9a803320ec00c8092801f012400786c30a16177402487a7013a101457940498d86012485d8b28813b07942e489cf16cd01be2798d7a80af310c5c281911a6d01466218b850e7634da024c6c31b8e42ec5ca40199ba2031a007c40519bd0026004800f0022008400c81fb0ea6003c004801906fe037c429879b0165006600780030265003e0378001001e012400c806f0a6639143618381029a153c4ca8b6b0e262d02007ce27009200241bf80510702003a028c04900de006436d87ff1c8a3ac418180d7109616642b3404980de006400486cb0af601242998e4500a207e402b8055013a138c85480c90dbe216408e80ff19f614bc1b192570de2444a04ec381017d014600c806f009214cc72286c300a20e040a68543132e2de43898b428093389c1c0801900de00241bf86c30092014406c8b7f017a2d32024c37f1c8a15645e78dcb102e1ebc385401980de00042ab8018801f2ddc06c800e803300641c0800906fe0274374837f00121ebc05240198aae0064004837f0712012474880ac80930dfc004801900de0e0436189a1170e036437490010e1618340ed87dd172e057c0ab8b9e8033155c004837f00320374056401980123f6c1bf8049170e2e34374806f00121b0c3d78019200218343d2880703b62e5c08b821702be2e7c60f84d30222052c230867d083a194c0c440df87020e244f740d1842e0d8a063cdc7173502f63688ef881630794057c6c3033102b605780ac814b20a45bb409d962601245c3406f814a06a2028d0a9023a0cf409a8363042e0342024c3ad02a100ee41a8ada8063107c89740098012000405280099c4e06a401883090ffe0484099837f035200c401d80090c9e0c243ff815d037a14cc02b81f30dee07040a3403b806206a418487ff06fe0024090830907c206ec365879704024e5459c40318352014471381a900de0124004837f006200ec32780b0807700c485083e900760a2c09b8007042e089c2ea83c906fe1b6c1a589450aca3b2476391b922d60b0c1058aab0ede0bcc58680df21f606048084031a1420fa401880c50e9500c62c190a107d200ec10b837f0db638dc00380fb0ad20274083803080df01240d480091c4e06fc1f440498352014471381a9009200240e0826f07b63a149ca82b480a30c2471340498352389c1848049035207ac028839b1d0a06ea028c1a90092076c1bf819f0d96160c05e86f107b603d42718051085e37e41ad806e80a314cc0638051102e1a6c3ce40f583b626640e540bd80920dfc0d48009033e160c365915b06fe02f40dd404983521ca418481210352012432781370012456c394837f01ea1604365864f03e602f40b5846706c104de041807f057103d6024800903521ca407a83e1035103d636d85810d96193c8ad837f1e4249ac8a280bd026e03d42ab8569160d04de1bf83b706ca3a4c1298fbd028a424a05ec0bd0df1012600481a90e5207cc0f5837f0092067c37886f507b60f840da80c501ea20341368359231e1afa024c13706fe01240cf41378106031460e4049801206a4024813707c1059636581f303b617342dd9074826f07cc0e78f2103e607ac15c816501f609b41ed86cb0df20d743b28136809300240d4804907c1073e07880aa8093456c02441cb8aae0142024cf2124d619bc8a2837f0db6155c2b486750091072623b84250419071e2038a5e826f04dc6fc84e90055001e10b900b000e21646e988da838b213c1e141c1841e07ac13341ad866a007c3878744820b0cd4366808d164a04141b18361043617cc2fa85ef217201a4734832482fb035c44d8fec824f0cd493c81ef1e722c9446992c706c500260048001014a0022086c10f134500260048e2681fb008400881fc8013000c07e8009021a18b40d68b3101a20482086c00901fa000c36d8633042e06b418487ff03760efc086864f12a607cc09086cb0f2e49dc178410d83760efc18487ff175a000c36d815d02c6104c09981f3042e035c2cc842917ee232c46d8189187a3922004c0fd035a0c24004812702fa403c7449111021905f63268d870c5a0c2400186db04c205f42b581370fb505f63ae80db1a2e05a658e80a70369049e0d680090c9a049c0d98952824f002431680fd035a1b6c0b4856b026e2e0c1df88a90c9a) (q (ReplayFast.packedGroup 6 0x1b0c286864302ee0e744e9400d800e4a642af8533085618244eb80031b9620a403780b11609001e07f8009000e00e40238d83062e36346e88eb1077e035c006804922b63ea432681b325fe254c05381f68093000c07a8d10808f03fc01c8007001201540248dd1008e076c361882b0eee000c4cf80590a921b0c41587770a1a1aac001888b0d522e1202ccb75068a30d2023c3092222011a024c05501fe001c4eb842b2532199c304853300ae372c41486c310561c2c95080490e3a201c2cb80b3232226343e68cbe80ab001c00480551b961b0c41587770a1a1aac0018059128e01d620384f680ab4a64299842b13ae001c02a406f97362dcc5b8828f153d01563048dcb0006015202ccb75186a24a45814057861206ec061864f0d5a1ccc97f80a10e55015641486c30e16201c02a8b9b16da2dcc4c38b7080ab1b0c3858807015e07946878aff15fa261c57c40498d861e3c41d90bb1a09010619e8dd28073001c0018120801f16ec49b4007807203fc00392ab0856360c020800f07c20c2412c8651100606fc1b1400f81fe001c4eb8d830072003c955859d0cce0efc0208eb101ae03dc0b780bb1d0a10ac36583c90006089c1eb8005005e15bc328828b022e493408891630252383415a832903b601240268ba51bbe34d456f404980923e4c7ba8ee91f623efc33c82c7012901260a290451fa241741618276808300e407f8007085601048ec92ab2532275c0019195100603e47f783de808303fc00780072556360c01c89d70cce372c05d8e85077e10ac304929900061b0c1eb926b0bee001402082b524c20592020c66707ae0014365865111e900e62c080ff000e4aac00783bf08564a646c189d700723ac427c80d7022e493402083e10612097c40182ab017a2c2a020ceb1022e4934251859d0cce02ec74286cb0792089c1eb8005073600bc097819506b21afc6b8928f0b8e4aec1f8813f007f00fc4878b0a807f013c333830f00b200fc0c781451e7e3dd42f08ee8807f42d4858843b1e2900e607f800713ae003c955842b2532000c7f783df007200fc1318803032d00fe94c83e10073000c7f783bf24d617dc97a8c3b0931003e003800f01fd00be09c928f0035006632b848902ce2bd2007c42b1b7e4aac0cc400781fe00240038019001e192c2c083171b1a0efc00e80ad0d221a5473f84c102f1003e00c83170006363400e802f0c122934007402f862e0f849358e7f0d25003e6e8800e803b0c5c10b862d01be4b1471b4019862e000c2c18eb11b1a0efc06b801901b6192c7e192ad08ea125c304815880333ac46c683bf01ae02a4006c317000601d4316815f01be198c00e9146800f03fc004800d000e00640018007005e160431989850d9646843338ed316fa35ec41d861107fe119408e803f02c2072a00cc00300123744361882b0e3a0102003c02f00aa138c10b8dd10d96001c0d483bf00320d8c78786b706760cf407d8411007e00e40d180490c0e10a449340199ba21b0c415877700aa138c10b8003026a0d6c00c8fc5023a406c01f80450a4a06f4024826b03460bac30486070b7606c45cc871e8033085c00183ff0822006447186091d1e4afa02ac0bb042e16042b48055029a0344015402f814a3744365802f09c6015c003c30901da07cc0034057805e027403786f303520efc36584e31b6e085c00181470c12015c329860508521f14472406f8ca21b2c00180d1023a00e41a986f880af399c037400d8012374436580ff00061b0c415871d038200348d086670082045c4c286331da62df495d8633251a49340e583091bea0e6a020cd7b1742348c69e8d75130a22cc1a08040801b160c0e7819f001a0e6c88881eb00ae05420e7c0bb0ad205420e0c009038202920e5cb371af635f41478d74838300246e880ff0d9600bc271809d03820c2408b80ed000f001c13080488383085c2c186cb0ca207040e58ea706c5072e27186cb026a0d6c08b82cb06a63ac498141c18ca2085c1af81bf8d6e15ba0decb8b163607944cf41a987b60f749358926805f1674017809d0d5e15a490641999c9e378a0b5c08f0856275c36487ff0f123ac4184825900e2249c59580e10146212c25d84bf11fa38f40b5849503323c3c87a836283331b2409c928f0901051e59b8d7b13da2e840a38c6482132cc43ff87891656249c9ca884b214a12fc08491a1130a18cc2524109842e235c30340bd9d624934955859d085618244eb800305d609640888803257606540c28f2b010e01346ef85bd0179015e74282171fce43dc17093c2801b138c3658217033e00340a88df9085e042419d8db7273a462494680051c6e4c6423d852a801b085c08b8003001a1adc75883db06c6493471b83bf000a3a6409a92e527820c143048c3d010e1c9402b82f8801b085c27181170d96000c097800d0331067e10b84e3022e1b2c0018315060649340cf8db7033205420cfc6b311fa49ec12b419989c6045c3658c3b11ae22ac213830a832b215413241918b7a1e1a0b8c86f0f3e123a0b5c6c90d721af462040c79b06031c0b8415d883e1b542de82050fca1fb43e385950cbe14642f385e924360b44255865d09aa15ca07fc0ff1b060654047800303324aac0b58191080e186c0ae8c250fda197c36b8e190203153426981008333275c07f419581fe360c00181952532) (ReplayFast.packedGroup 6 0x39ac169856f005e1a2c1ed80b925ae243c4ff92971a2e243c6e189fb1406055c4fb400f802e001c0fc842b0c124a641e486c9004a006c1f083dd05d601c41a683bf0cda003c3c6923f00660b4c283816f0a66148c292835d00a2144c05284a9010e16ec075818d0b4e17343a187ed0fde1f5435586e10b22222c57c8c2f053633da007c3e1000e0f741df832101e60d34336842b253201c40fc878d0c6a003c0198525187600d48628f1b0882430a007d29908560f840388007001e30ec77a8407141e07944fc400fa53210ac1f0807107ba1824364852506ba30ec64486070d664bd424c800e806701bc78d81452039006e00b80070856182494c80330c6a00e400d923f06fa2e6c3d78e00807306ac1a691192822011a00dc007002e4a64019842b0c1214cc6e580251416006c03981f905a618d40d586c907b60efc06b842900aa00e402e84c30a3642e42f78f0e80bb10ac00392990c6a06ac1ed83bf01ae10a4364806b01aa01cc6e585330a62136c35c80d300ba243c0518651030101761ce89f880ab182402885bb1416372c0d84047a1ee027200dcd93003500ce94c8563004b005c0038583004a0f841ee83bf064203cc02a8184804b00942158007253218d400b92ab03f21b240d580730066028402c85f30bea17bc0348094804b10ac0039299002e4aac6e581f90a66282c0238071069a168401282d30ade194401983dd077e14a402ac111257500ce0d5911901410096012819b100600ca023ca0b08564a6431a85832556372c0fc85330d920f841ed819b035601cc1df80b901ae035401282d30df2194427c8117100600e416592651876072201cd29908561b2419e922d008d009633d80250935005e00b8e9f0072010c09040498d923b8c1b2404388561a2c94c8071000e07e4364804305a623d2021d2ab08564a5c94c8071008613fc7f78db500ba34542188054808719ec4a681a105521b240174039802e3a7c0908007069a10ac94c807125563fbc02e8803079603e200bc01707c100ce01293751e5500966c98dde803720a45074017802e048494b8f21050a49ac003807303f21b249558025079a39fc0da85f71a2e224401787a30036016401c871b0031006e0fc8060802f048421580070c6a49ac94c8073033603640fc85330c124aac00b819900b2425c51780491fde00cc5e44017800e10ac31a92990d9217cc2fa85ef002e1bc404b4017a55610ac00386350bde17d49358f21050a4a6403981f90d92005c00d923f05a6011c2eb87a30272017400c401ba4d64aac21580070c6a17bc00b929900e6066c0fc85330d92012405682d30035005e6cd917101e2005c39592f5008502b60fc853300920b4c2eb8a590f46017424440498cf603646d680490b1629aa01ac14b0069003e2b18dcb0826001c50588131dea003c02840ab8826204c860814b1e6902a688b82491e6902968848f3e80c3243c5044025804a087c0cc4025804a0cec3a2405980b20182050c3db03320d34a08409da23206ac1b284c72785025e1ed809589f242e2043d0bf046e3c6a037c14302963bba030c5af1e663cba02cc23d0456090c7a34055891229640f081e31539014628f84808093372c361929d0cf5011e0128013004e395c73285628073087c740821c800f000c0048007007222b43b888f107421bac04889550b7e011c18480970339011e2df88ad012242744704039800e000c02480070072000c3cd8d83008e1d6459a4039800e000c01c8049a532157c57b40398092001c0668051078600e2028c049000e007c0088023004223240638049000e033c0b9859f0fa10126003801f0022000c02488950239012600389d7012229c40248309033a25440ed818a8093001c0668d83019e275c33580110042000c0ff895d128622c44a8889912ae134c32a81e52265003600f80110239001e0048007001a360c0018ba10742319201cc2171b9218bc1b28e4f119a443a006c003000e1ec400380030012003401c8007001a000c2159299011e18242af816b133602d45d58137018100e608383090ffe04ca006c0070006002400680471742001c00683a10072011e00189d708564a6433387330c1214cc02b819b008e038c5c684d30b5a04943ee404786860e8402387ed0dae01246258b150b59012602387e7100e1fb436b8049188e1344614404981ce261c62740479166018201cc00918c900763d3810b0ba5003600380030f5d001e07f8007001a0c5c5988003003a2e0c8ad864d175a05f45f58691034a06cc97f89531ade1d6c61d8d98803b00340048047001203fc003800d1b1a007401c40478006360c5d040399b06319200ec3b31b06011c1a287790eea177432c8fcf003a2cc4001803902b6014458840479b062f8201cce0b13c5003607f80070012003401c8003174206bc6e887330d8620ac3bb850d0d56011c56a8c610161011e7228533035e1ccc1a281e5162204244458b028073002407f8007001a00e40dd8dd10766000c361882b25421ddc32c8c6517420c241a28e8703b609c415b864f02c500e600680091ba21b0c001882b0eee2cdc0a38ba103ca0d14630400d800e03fc0b58007011e02ec07f92990abe14cc215860913ae1b24006830903761ccc5d6819b0cce3a146e58057018607a40ed82b5010e09fc0558265002e0d642e386bf09b6)))) (q (q (ReplayFast.packedGroup 6 0x14cc014801d0ea6076c035800100c50076014805d0072003c0478029003a00dc04992990abe10ac36480870ffe2cac08d8071014e104c203831c8127137c26e837d16f1021e6e5842b0c124a642998829253214cc6d1899a806f003c94c855f00a5007694c80070abe023c01b8335003900de21586092532157c299808f000e01bc03a805500ca078401b84df15ce101c034888d10c100de1be803680df4a642af812080a70df45bb4029801e4a6421580070c12157c04780290ea6076c01a805304321f0c2ee8c02806b001c530401d803a3262014c00f2532157c299800700de00d40398a1b00ca00a426f8da317360de45214073a532157c21586c90ffe2cac08d8071014e204c209831c806b003c94c842b000e18242af8533011e1b0c039803500ca00a4374840709ee1f0c3e085dd2362174c5068a39131e3622039c00f2532157c299800714c229dc4bc8a1f146a222c39e815b0f7a066c32c84c907b901be21586092532157c299800700de01d40328029074e01ca03ac7890ffe2cac1df8dda80df001c03740738dd220a2037d299085618242af85331d2228bc4148a6080cb01941be838316a9019651d8379142500d601a896506f225aa014c029141d016e20391aa802b1d4c19a81b7164a027c1b1400f80de4a5c364800f002a000402d8065085601cc0038609248614cc1c18bbb192101be00a800f0ea6000402d806500e6076c21592990c1214cc0374073870631ca032c05b002a003c3a9800103b60194215862b25321824299806300df0e0c5dd840721363282032c00f002a016c21586c9000e000430492430a66018c0328bbb070632a2032c6090db1018e1c18c7c80b7001c00a805a801f003c01c402986f228da007c00f002a00a4215862b000e2e0c3ae807300b6018c209837d06222ddc20380651ed608f411880a9096e3d2a031c3110c9a1d5c0b492fe80b74a6421586090a6629845dd8a92806f0e0c5a84029802a001c94c85330052016c003842b0c124a64299802906fa2ddc36c8b9e8053287c5308a35080e1bac1d0878e802b003c0038015066a00dc0148063066a10ac955862b002d018e00a8119000206dc00781410d920cd401b8029000e018c3fa89df0551018e31a8e1b002d0056007801500c501a61c18b52802b001c025842b0c56182495580070eba01cc00a805b0b3a0df45cb8b7f1bbe055c1c28a2516d1005600a8a7e80c7003c003803b0097011c72a8a488077001c21592990c1214cc01d804b00bb0df45cf404b800e10ac30492990a6600ec025805b86fa2e32025d2ab00960df42698b9b11661fb43f386d7100e27942d6404b83c608f42698ddf174500ee54b803b143e28d437583a1015d00ee1e4828b0d86287c53f887510e228d426983430dd603a44238791104e1f742d4815280370cd400e801a806738349638744803b0cd43a98115021e01b4706400f801e007402e80330076001c02d83832532158c215862b066a326419a86c90ea63cb49648115009625bc03681cd06be0d8c2928e61255e0bf417a832b016e1794116405b801e007402e803300760e0c01992ab00ba0464007801d00764a64215862b0c12001c032853300b610141ff8c6f13be06dc32585811a2a125c24884b900c5016e2e987ed0cbe117c643841f194d00ee94c8533085618ac3048007007629ec2de87a70fca1fb42ca86ab00b601d452d405b885618ac53d8609066a4aac53286d5083e17a410181131c1900ee94c8533085618ac30480070076016c4d2806901ba2982034c40714c1016e51b8a41080e426a01dc007023206dc7ec822f25564a64299842b0c5618243398007007610141ff882114b21f7432585810b5a10d42268d15092e124425c8f2280773804438887514d605745464033803a003c019805b00d20e0c01d8c790c42154c035c4071a5e174a01dc61d0aa6134c032803b1c0e101c63e403b95b600ec2038e0880b700cc00e800f000e29fc035855300b628140e38a5f0752037202dc553034e186c269805b09a624ec4fc406b946e2914203883f0c3601863d287dd020100ce003800f003a0174019806100d30e0c64a4061800e00cc1c1811915da32c431086c309a60bb434188070fce42dc2e686a121d22712019ca7f02324aac019861b152d00ce7ec8553045e20843ee80330b56134c5d2405d801e00e6023803880ab0e0c1be8a9a808f0e0c1be8b5e8073001c52480071ca900d61c1837d132100ce4ef85ac803b076c3a9801c804b101c064401d800e491a00dd183002f005c7408e62802f200c1b040158d8628d45468a7714d6024c50f400f80024a64215800703f2005c0079297002a0f84038868b00364aac012923f05a6370c00e8032804b001c94c842b07c201c4345801b255607e473582d31b8602aa00dc1f90ac616742b782a906a60b4c0bd8384802b10ac0079297002e001c0fc92990d9201cc00d92ab004a48fc1698b7d1b86007400a9119060e012200ac00707b601641df821f002a048a00ec609247e001c0fc85230a4a00d43448837098a11941be801d0fca165c324403587b60d7402c402580364aac215800700e64a5c6e581f90c12282c73582d31b8607a200dd2990856001c039929703f21b242b1801b247e0b4c2b7868b07b601641df821f09f2074a00dc56300e64a5c0fc86090d92) (q (ReplayFast.packedGroup 6 0x4ec0ba400f8c36184c5c7400d8c62456a005ca2706d62872004c00500f1001e1e683df01964082002c005000e252a002c00500261d4c0068335008a002c0018007002200240079297255610ac082801503de0394213810d0826315a00ac00d0026001c00280030012003c94c8533255638140059297066a1d4c022801103861b94566806d063e14341af839d060a1aac26f82f91bde01da009c00d000a0cd4366800b177e000c0038009001e023c94b80131bc2011400c81ef01ca00ac609852d00823ae42f7853318d2005c1c180150c4e326a00cc007000a000c004800b001a0cd46f08e050d8a004c022800f252e1b3429e831f00fa01b446583631cc237042938609031231a49ba8653003215343d44019947e280402f8a8480234c1c12992c506bd002e0068005066a000c00380190ea60114004800f011e15d4955929926ea0044046800b06c60d7c17a92e50a4614949578e69275e1dec13d838506560e3c0dc830505fa4b540c985e5046237dc0aa400b8de20b74963881500da002c1cd8e708033003400280030d9a001c000800f011e4aac94c8e050032006c0938647003a0e0c64f401d950629bc528848d14f1006e0068005066a0d8c28f804100061b340098f2d11b90066002800d0032001c0018001001e4aac16e801b0c9a435c09387530306205415c401b800a000c7098012803300240028003000e15d40074017947e29e44b98a5d150a1b14122400d801a001400483351cc6086c4018066801b003400240138ea60012007cc8d150e0e0c64e400d866a000c00b811300661d4a004c001000b003c0098005000e00340478022800b006401780071ad20014184800d000e4a6463485330ab60f840cd800917260e84629400d801a004e6c18028801b0084003801b244638cc00689db003a4a6429980128043006c00280070046001c4ed842b13ae182433380570059006e0038023000e275c6a18d1b1aba358c00f8d66800b001400cc6db0051001600d8005000e00640478020803300c400d8019000e008494b800500ea00e2018c01b0032006c01b80070062008400280390ffe0c6c0704031803600dc0fc80070c9600d45c88b211a322a1c31b8d5b0c2e077c01e8030806b192c00284830ce616942158039035e1ffc3c480351b8620dc344807105aa200c05b82a902da0d4c0c382fd0946013c166807b0e1100e60378004806f001c31a842b1ad100d625c8e3912e1006e00d802f800e0a5a009c4dd073a001c009401d8f2631d200dc0050036023c00e402d9a36359c6818cd908ba357200dc01b000a00b4722816b0acd00b6090801b800a001c4ed801b172100860108a868053001c011c01b172500861be8b90803f184c05f401d800e35a2002c00717260014003801b870235a200cc007142d004e3748c8b170100460098027026a071445d4005800e001414b400d96f60de463f4005800e00144eb8a89000e0032002c0050022360c0fc4011800a07e4215800504be0f84002800703364a64299801118d22a9c0044011a532156c05d87c4800b00146c1800f800e2a24006c37d172500162ba92990a6610ac3048007154e31a4002855b001e0bac006882b0f82350c5cc8076801f4a64002855b000e31a4553853307c2066c004c00d10561f046a1882709a601da002c005085609640cc92e104c6001c2ce880306c60ca47958ddf009a358c68d8d2b0d8e17040968d42800b0f6c1df83c9253214cc3c683e100123ac406b84a3017611cc11386c90b3a199c002856f005e194427c8117249e09941ac8d710d7e171c947840f25764b5c01f4009800e0022006c6c50d8e2dba004c9e118a6350c6958d1b03421c12003c00f001a001c0048a99070632ca007c001001e0034004837d1741003e006800700122a62006c00f019a007c003800d066a0004008808f0272019a008c01b003e0044010875303f6047c2158001066a01fc04186c91bae026c37980ef253218ac00c88151cf20d8c044805080374aac00cc00103590036007800700220244011801d001a023c94c85330abe106400c8029080e00b4045801a805b03f40628011260e033404c832500aa214c0544029801e007400692990abe006401488a9006900a60069299001e225400e855f0032023c049808700b900360078011003e0034091401986fa228a006d2ab000e003c0068065003a03140089307019e03340428081110a166c3928019085618ac1e18048803303f406680c5010a01fc041809914360c9402a885310be0bb47508571223d003600e8007001e03f40628011260e033400f802108564aac00688a90c56087c0cc8e0d00b21adc34591190ade010a006d2ab001e033c0119299079603140668885000e03f40089307010a01fc0418081001a160c0c28c3b02fe00ec0818018803b003c003887680370e0c1be8069173600b45a7400f801e10ac94c855f011e001c00e862b002e00a400d8035008e0c443ff8120806b023c00392990abe10ac31580170c1214cc049840709e21f0c2ee8711248e173c2de837d1551006e003800f011e4a642af842b003a18ac00b80530051005e19a801b002e07bc3a94029801e001c00e8029009610ac94c855f006a01cc09040358c561824299840709ee1f0c2ee8205143221845014029a532157c01a401d801e10ac30492990abe) (ReplayFast.packedGroup 4 0x243178b9680170084009801b003218bc00580051801003641f840700c1002e0118019001a00a4010801313b6023c00d80050c622fec00d8609000a16f40058be317b6016c433400b875e0014005802517b1002e002800a8053006436485d500360084002800d011e00a402589670ffe06bc2bf813d00e224cc37c868b0c6900a60028bfb003618c4014808f000a4a642af800b17cd00a60028c08801b0064013802306f200145e2801b0c1200340028bfb176e064455f400d8d9200140dd8733001a2ab43238bfb17ae2edc37583a1235d009e01080128047001459e402186e600141be8b3c800f001c09e907e803b00045cf400b82562f7a004c009003a0004005401d80062e82008c01b06d600445c68003003600441b78373000228f200dc017085600660028cdb1815005e0008015800a2f141bc8383167a000c514400b800a052459d80050292002a008c0150002004400b8e25000a005c0088c0a802f00140a74011802a0044322800102410046008801588560022008c0150f121ffc722889505b2212c06b8fc701e6270c2d180010a420044126401588560054004c009198100560658e45109612fc2cc85670a0218f4126400d93ae00340dd86670185004e0028a1f06d628a2004c003001100462808eac800f001c71c83df004e))) (q (ReplayFast.packedGroup 2 0x7c5bf400780160dac1bb8009004e275c007400580160dac0108a1f0022002c1b5837700122e34047836f000a18c4317801300322d745ac8b530a82107c098800702562d42003c55f000d0066005836b06ee00245c692990abe004400986310c12023c5cd8b93003a2dfc0b88b7680270044005836b06ee) (q (ReplayFast.packedGroup 1 0x16005836b06ee00240028d83004d0016005836b06de2d7c005836b003a002c1b58b93000e0014005836b06ee002401389d7001a2ddc9558b9b172e) (ReplayFast.packedGroup 0 0x50002001c0018a4906de0052003c373002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39799 : (runProg 6 (evenMask 217) (s39799,get4 s39799 0) p39799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h117 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39799 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7016,(R u1 Z6 1)⟩,⟨(R Z916 u114 114),(R Z5067 u114 114),(R Z7825 u104 104),(R Z916 u114 114)⟩,⟨(R u36 Z1715 36),(R (R Z5502 u63 63) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2661 u123 123),Z6245,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4201,Z7275,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5178 u114 114),Z1049,Z1049⟩,⟨(R (R Z1923 u109 109) u117 117),Z5620,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6512,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4524 u109 109),Z7490,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1210,Z5274,Z1210,Z1210⟩,⟨(R u74 Z2177 74),(R Z5777 u114 114),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3321,Z6762,Z3321,Z3321⟩⟩,⟨⟨Z693,Z4927,Z7660,Z693⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5391 u109 109) u114 114),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u126 Z2391 126),Z5886,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3583,(R Z6851 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7194,(R u65 Z29 65)⟩,⟨Z967,Z5089,Z967,Z967⟩,⟨Z1791,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨(R u36 Z2682 36),Z6308,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z289,Z4264,Z7309,Z289⟩,⟨(R Z1102 u54 54),Z5199,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z1976 u104 104),(R Z5643 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2942 57),Z6616,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4594,Z7520,(R (R u74 Z489 74) u76 76)⟩,⟨Z1231,(R Z5301 u114 114),Z1231,Z1231⟩,⟨Z2220,(R (R Z5815 u63 63) u127 127),Z2220,Z2220⟩,⟨Z3385,Z6785,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4951 u63 63) u127 127),Z7701,(R u12 Z771 12)⟩,⟨(R u62 Z1507 62),(R (R Z5417 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5984,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3649,Z6867,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u93 93),(R Z7222 u104 104),(R u65 Z67 65)⟩,⟨Z983,Z5122,Z983,Z983⟩,⟨(R u36 Z1825 36),(R (R Z5563 u93 93) u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2735,Z6396,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),(R Z4340 u109 109),Z7403,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5222 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5717 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6684 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4670 u63 63) u127 127),Z7582,(R u12 Z551 12)⟩,⟨(R u28 Z1290 28),(R Z5330 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z5841 u114 114),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨Z3458,Z6804,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4983 u109 109),Z7770,(R u1 Z823 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5440,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6043,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z6883,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4162,Z7257,(R u36 (R u12 Z159 12) 36)⟩,⟨Z1012,(R (R Z5156 u63 63) u127 127),Z1012,Z1012⟩,⟨(R u36 Z1843 36),(R Z5584 u93 93),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2851 u63 63),Z6460,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4380 u93 93),Z7457,(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5240,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R (R Z5746 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6724,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4732 u63 63) u127 127),(R Z7618 u104 104),Z620⟩,⟨(R (R Z1390 u92 92) u123 123),Z5363,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R Z2289 u100 100),(R (R Z5858 u114 114) u117 117),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3522,Z6823,Z3522,Z3522⟩⟩,⟨⟨Z877,(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z7790 u104 104),Z877⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5473 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2630,Z6180,Z2630,Z2630⟩,⟨Z3762,Z6955,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z7023,(R u1 Z16 1)⟩,⟨Z940,(R (R Z5072 u63 63) u127 127),(R Z7836 u104 104),Z940⟩,⟨(R u36 Z1728 36),(R (R Z5507 u63 63) u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2666,Z6264,Z2666,Z2666⟩⟩,⟨⟨Z259,(R Z4221 u109 109),(R Z7284 u104 104),Z259⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5182 u63 63) u114 114) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,(R Z5625 u109 109),Z1931,Z1931⟩,⟨Z2911,Z6528,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u117 117),Z7498,(R u65 Z427 65)⟩,⟨Z1219,Z5283,Z1219,Z1219⟩,⟨Z2198,(R Z5784 u117 117),Z2198,Z2198⟩,⟨Z3328,Z6768,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),Z4934,Z7667,(R u7 Z710 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5397 u114 114),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2401,Z5910,Z2401,Z2401⟩,⟨Z3596,Z6855,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7199,(R u65 Z33 65)⟩,⟨Z971,(R (R Z5101 u63 63) u127 127),Z971,Z971⟩,⟨Z1808,(R Z5537 u93 93),Z1808,Z1808⟩,⟨(R u36 Z2686 36),(R Z6332 u104 104),(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z294,(R Z4292 u114 114),Z7347,Z294⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5647 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6636 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4614,(R Z7541 u104 104),(R u12 Z496 12)⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨Z2233,(R (R Z5825 u109 109) u114 114),Z2233,Z2233⟩,⟨Z3425,Z6789,Z3425,Z3425⟩⟩,⟨⟨Z782,Z4964,Z7712,Z782⟩,⟨(R u62 Z1515 62),(R Z5422 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6000,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3658,Z6871,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),Z7227,(R u65 Z71 65)⟩,⟨(R u28 Z987 28),(R (R Z5126 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1829 36),(R (R Z5568 u93 93) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2744 u54 54),Z6416,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4348 u114 114),Z7417,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2036 36),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6696,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4688 u114 114),Z7597,(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5336 u93 93) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u12 Z2255 12),Z5845,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),Z4989,Z7774,(R u65 Z843 65)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨Z2570,Z6056,Z2570,Z2570⟩,⟨Z3719,Z6908,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4176 u117 117),Z7261,(R Z188 u76 76)⟩,⟨Z1019,Z5163,Z1019,Z1019⟩,⟨Z1879,Z5601,Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),Z6470,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4396 u93 93),Z7461,(R u7 Z342 7)⟩,⟨Z1177,Z5244,Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6728,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4907 u93 93),(R Z7625 u104 104),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1395 28),(R (R Z5372 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R (R Z5862 u63 63) u114 114) u127 127),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3534,Z6828,Z3534,Z3534⟩⟩,⟨⟨Z888,(R (R (R Z5053 u63 63) u117 117) u127 127),Z7796,Z888⟩,⟨(R u1 Z1672 1),(R Z5483 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6200,Z2637,Z2637⟩,⟨Z3778,Z6974,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7032,(R u65 Z20 65)⟩,⟨Z947,Z5079,(R Z7845 u104 104),Z947⟩,⟨Z1756,(R Z5512 u93 93),Z1756,Z1756⟩,⟨Z2671,(R Z6276 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z265,(R Z4240 u117 117),Z7288,Z265⟩,⟨Z1079,(R Z5188 u117 117),Z1079,Z1079⟩,⟨Z1957,(R Z5634 u117 117),Z1957,Z1957⟩,⟨(R (R Z2928 u104 104) u128 128),Z6580,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u74 Z473 74),Z4562,(R Z7507 u104 104),(R u74 Z473 74)⟩,⟨Z1223,(R Z5290 u109 109),Z1223,Z1223⟩,⟨Z2207,(R (R Z5788 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3341,(R Z6774 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4939,Z7674,(R u7 Z719 7)⟩,⟨Z1459,(R Z5406 u114 114),Z1459,Z1459⟩,⟨Z2423,Z5942,Z2423,Z2423⟩,⟨Z3611,Z6859,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7206,(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R Z5112 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1816 u100 100),(R (R Z5545 u93 93) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2710,Z6352,Z2710,Z2710⟩⟩,⟨⟨Z298,(R (R Z4312 u63 63) u127 127),Z7374,Z298⟩,⟨Z1118,(R (R Z5207 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6652,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4633 u109 109) u117 117),Z7551,(R u12 Z503 12)⟩,⟨(R u57 Z1253 57),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2241 u123 123),(R Z5830 u109 109),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3445,Z6794,Z3445,Z3445⟩⟩,⟨⟨Z804,(R Z4969 u93 93),Z7719,Z804⟩,⟨(R u62 Z1520 62),(R Z5426 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2487,(R Z6012 u104 104),Z2487,Z2487⟩,⟨Z3672,(R Z6875 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4126,(R Z7233 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,(R Z5142 u114 114),Z997,Z997⟩,⟨(R u36 Z1833 36),(R (R Z5575 u93 93) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6429 u104 104),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u117 117),Z7435,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z5738 u114 114),Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z6709,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 (R Z568 u10 10) 12),(R (R Z4708 u63 63) u127 127),Z7602,(R u12 (R Z568 u10 10) 12)⟩,⟨(R u28 Z1349 28),Z5342,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2259 36),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3498,(R Z6813 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),Z5010,Z7780,(R u65 Z851 65)⟩,⟨(R u28 Z1612 28),(R Z5460 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2585 u54 54),Z6080,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3737,Z6914,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4185 u63 63) u127 127),Z7265,(R (R Z192 u76 76) u100 100)⟩,⟨Z1023,(R (R Z5168 u109 109) u117 117),Z1023,Z1023⟩,⟨Z1894,Z5608,Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z6480,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4416 u93 93),(R Z7469 u104 104),(R u71 Z362 71)⟩,⟨Z1198,Z5261,Z1198,Z1198⟩,⟨(R Z2157 u46 46),(R (R Z5760 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3197 126),Z6751,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,Z4914,Z7637,Z654⟩,⟨(R u28 Z1401 28),Z5377,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3550,(R Z6834 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z901,Z5058,Z7806,Z901⟩,⟨(R u65 Z1695 65),Z5491,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,(R Z6213 u104 104),Z2645,Z2645⟩,⟨Z3784,Z6986,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7182,(R u65 Z25 65)⟩,⟨Z958,Z5083,Z7851,Z958⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5516 u93 93),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2677,Z6292,Z2677,Z2677⟩⟩,⟨⟨Z270,(R (R Z4252 u63 63) u127 127),Z7295,Z270⟩,⟨Z1088,(R (R Z5192 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z1972 u104 104),(R (R Z5639 u114 114) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2938 57),Z6596,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u74 Z485 74),Z4578,Z7516,(R u74 Z485 74)⟩,⟨Z1227,Z5295,Z1227,Z1227⟩,⟨Z2214,(R Z5805 u114 114),Z2214,Z2214⟩,⟨Z3376,Z6778,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R Z4946 u114 114),(R Z7680 u104 104),(R u7 Z725 7)⟩,⟨Z1470,(R Z5413 u117 117),Z1470,Z1470⟩,⟨Z2432,Z5968,Z2432,Z2432⟩,⟨Z3642,Z6863,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3918 u93 93),Z7218,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u28 Z979 28),Z5118,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1821 36),(R (R Z5551 u93 93) u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2717 u100 100),Z6376,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u7 Z311 7),Z4328,Z7384,(R u7 Z311 7)⟩,⟨(R Z1126 u94 94),(R Z5216 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5713 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6668,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7567,(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z1271 121),(R Z5323 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2246 12),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4976 u93 93),Z7728,(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1577 u63 63),Z5433,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6028,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3691,Z6879,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,Z7242,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,(R (R Z5147 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u36 Z1837 36),(R Z5579 u93 93),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2837,Z6444,Z2837,Z2837⟩⟩,⟨⟨Z334,Z4364,Z7453,Z334⟩,⟨(R u71 Z1163 71),Z5236,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R (R (R Z5742 u63 63) u114 114) u127 127),Z2054,Z2054⟩,⟨(R u57 Z3034 57),Z6719,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,Z4722,Z7608,Z606⟩,⟨Z1378,(R Z5346 u114 114),Z1378,Z1378⟩,⟨Z2269,(R Z5854 u114 114),Z2269,Z2269⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩,⟨⟨Z859,(R Z5034 u109 109),Z7784,Z859⟩,⟨(R (R Z1653 u92 92) u94 94),Z5464,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2620,Z6096,Z2620,Z2620⟩,⟨Z3754,Z6926,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4192,Z7269,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R Z5172 u114 114),Z1041,Z1041⟩,⟨(R Z1919 u109 109),Z5614,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2888,Z6500,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4466 u63 63) u127 127),(R Z7481 u104 104),(R u71 Z368 71)⟩,⟨Z1206,Z5270,Z1206,Z1206⟩,⟨(R u74 Z2166 74),Z5772,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6758,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4920 u63 63) u127 127),Z7654,(R u74 Z679 74)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5382 u109 109),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R Z2320 u46 46),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3568,Z6838,Z3568,Z3568⟩⟩,⟨⟨(R Z912 u114 114),Z5063,Z7814,(R Z912 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5497 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6232,Z2652,Z2652⟩,⟨Z3805,Z7003,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z7019,(R u1 Z7 1)⟩,⟨Z917,Z5068,Z7828,Z917⟩,⟨(R u36 Z1723 36),(R Z5503 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2663 u123 123),Z6248,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4212,Z7276,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5179 u114 114) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5621 u117 117),Z1924,Z1924⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6516 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4528,Z7495,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1213,Z5275,Z1213,Z1213⟩,⟨(R u74 Z2180 74),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3322,Z6763,Z3322,Z3322⟩⟩,⟨⟨(R u74 Z696 74),(R Z4929 u109 109),Z7661,(R u74 Z696 74)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5393 u109 109) u117 117),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u126 Z2393 126),Z5890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3585,Z6852,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7196,(R u65 Z30 65)⟩,⟨Z968,Z5091,Z968,Z968⟩,⟨Z1802,(R Z5532 u93 93),Z1802,Z1802⟩,⟨(R u36 Z2683 36),Z6316,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z291,Z4276,Z7326,Z291⟩,⟨Z1103,(R Z5200 u109 109),Z1103,Z1103⟩,⟨Z1977,Z5644,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z6620,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4596,Z7531,(R (R u74 Z490 74) u76 76)⟩,⟨Z1232,(R (R (R Z5302 u63 63) u114 114) u127 127),Z1232,Z1232⟩,⟨Z2222,(R (R Z5816 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3386,Z6786,Z3386,Z3386⟩⟩,⟨⟨Z774,(R Z4952 u93 93),Z7705,Z774⟩,⟨(R u62 Z1509 62),(R Z5418 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5988,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3651,Z6868,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,Z7223,(R u65 Z68 65)⟩,⟨(R u28 Z984 28),(R Z5123 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1826 36),(R (R Z5564 u93 93) u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2738,Z6400,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z317 7),Z4342,Z7404,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5224 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5718,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6688 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z4672 u63 63) u127 127),Z7584,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1299 28),(R Z5331 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2252 12),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3469,Z6805,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z825 1),(R Z4985 u114 114),(R Z7771 u104 104),(R u1 Z825 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5441,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z6903,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4166 u114 114),Z7258,(R u36 Z160 36)⟩,⟨Z1015,(R Z5157 u109 109),Z1015,Z1015⟩,⟨(R u36 Z1844 36),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2857,Z6464,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4389 u93 93) u109 109),Z7458,(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5241 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z5748 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6725,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z621,Z4904,Z7619,Z621⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5367 u114 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3524,(R Z6824 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z879,Z5049,Z7791,Z879⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨Z2631,Z6184,Z2631,Z2631⟩,⟨Z3763,Z6957,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z7024,(R u1 Z17 1)⟩,⟨Z942,(R Z5074 u93 93),Z7841,Z942⟩,⟨Z1729,(R (R Z5508 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2667,Z6268,Z2667,Z2667⟩⟩,⟨⟨Z261,(R Z4222 u109 109),(R Z7285 u104 104),Z261⟩,⟨Z1076,Z5185,Z1076,Z1076⟩,⟨Z1937,(R (R Z5626 u109 109) u114 114),Z1937,Z1937⟩,⟨Z2917,Z6532,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z428 65),Z4544,Z7499,(R u65 Z428 65)⟩,⟨Z1220,(R (R Z5284 u63 63) u127 127),Z1220,Z1220⟩,⟨Z2200,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2200,Z2200⟩,⟨Z3331,Z6770,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z713 7),Z4935,(R Z7668 u104 104),(R u7 Z713 7)⟩,⟨(R u28 Z1416 28),Z5401,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2402,Z5918,Z2402,Z2402⟩,⟨Z3608,Z6856,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7200,(R u65 Z34 65)⟩,⟨(R u28 Z972 28),(R Z5104 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1813 u100 100),(R Z5539 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2697,Z6340,Z2697,Z2697⟩⟩,⟨⟨Z295,Z4306,Z7362,Z295⟩,⟨Z1109,(R Z5204 u117 117),Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R Z5648 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z6640,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4616,Z7542,(R u12 Z497 12)⟩,⟨(R u57 Z1239 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u123 123),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3427,Z6790,Z3427,Z3427⟩⟩,⟨⟨Z798,(R (R Z4965 u63 63) u127 127),(R Z7713 u104 104),Z798⟩,⟨(R u62 Z1516 62),(R (R Z5423 u93 93) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6004,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3663,Z6872,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4116,Z7229,Z88⟩,⟨(R u28 Z988 28),Z5138,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1830 36),(R Z5569 u93 93),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2812 126),Z6420,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,Z7421,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5228 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z5732 u114 114),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6700,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R (R Z4692 u63 63) u114 114) u127 127),Z7598,(R u28 (R u12 Z563 12) 28)⟩,⟨Z1341,(R Z5338 u93 93),Z1341,Z1341⟩,⟨(R u36 Z2256 36),(R (R Z5846 u63 63) u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3491,Z6810,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4990 u63 63) u127 127),Z7775,(R u65 Z845 65)⟩,⟨(R u28 Z1607 28),(R Z5456 u109 109),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2581 u54 54),Z6060,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3722,Z6909,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4180,Z7262,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1020 u92 92),(R (R Z5164 u63 63) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1885,(R Z5604 u117 117),Z1885,Z1885⟩,⟨(R Z2874 u117 117),Z6471,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4400 u93 93) u114 114),(R Z7463 u104 104),(R u7 Z343 7)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6748,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4908,Z7628,(R (R Z650 u93 93) u109 109)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5374 u109 109),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5863 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3545,Z6831,Z3545,Z3545⟩⟩,⟨⟨Z891,(R (R Z5055 u63 63) u127 127),(R Z7798 u104 104),Z891⟩,⟨(R u65 Z1689 65),(R (R Z5484 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,Z6204,Z2640,Z2640⟩,⟨Z3780,Z6976,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,Z7173,(R u65 Z21 65)⟩,⟨Z948,(R Z5080 u109 109),(R Z7847 u104 104),Z948⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5513 u93 93) u109 109),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u36 Z2672 36),Z6280,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z267,Z4248,Z7290,Z267⟩,⟨Z1081,(R (R (R Z5189 u63 63) u117 117) u127 127),Z1081,Z1081⟩,⟨Z1960,Z5636,Z1960,Z1960⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6584 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u74 Z476 74),Z4564,Z7508,(R u74 Z476 74)⟩,⟨Z1224,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1224,Z1224⟩,⟨Z2208,(R Z5794 u109 109),Z2208,Z2208⟩,⟨Z3372,Z6775,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4941,Z7675,(R u7 Z720 7)⟩,⟨Z1461,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z5956,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7209,(R u1 Z41 1)⟩,⟨Z976,(R Z5113 u93 93),Z976,Z976⟩,⟨Z1817,(R (R Z5547 u93 93) u117 117),Z1817,Z1817⟩,⟨(R (R Z2713 u100 100) u114 114),Z6356,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4313 u93 93),Z7377,(R u7 Z304 7)⟩,⟨Z1121,(R Z5208 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z6656 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,(R (R Z4636 u109 109) u117 117),(R Z7560 u104 104),Z519⟩,⟨(R u57 Z1254 57),Z5310,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨Z3446,Z6795,Z3446,Z3446⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4971 u93 93) u109 109),Z7720,(R (R Z805 u76 76) u79 79)⟩,⟨Z1553,(R (R Z5427 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2493,Z6016,Z2493,Z2493⟩,⟨Z3675,(R Z6876 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4128,Z7234,(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,(R Z5144 u117 117),Z999,Z999⟩,⟨(R u36 Z1834 36),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2825,(R Z6432 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4358,Z7438,(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5232 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2047 36),(R (R Z5739 u114 114) u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3022 57),Z6712,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4709 u117 117),Z7604,Z599⟩,⟨Z1352,Z5343,Z1352,Z1352⟩,⟨(R u36 (R u12 Z2260 12) 36),Z5850,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨Z3500,Z6814,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5020 u63 63) u127 127),Z7781,(R u65 Z853 65)⟩,⟨Z1614,Z5461,Z1614,Z1614⟩,⟨(R Z2586 u54 54),(R Z6084 u104 104),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3738,Z6918,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4186 u63 63) u127 127),Z7266,(R (R Z193 u76 76) u100 100)⟩,⟨Z1027,(R Z5169 u109 109),Z1027,Z1027⟩,⟨Z1895,Z5610,Z1895,Z1895⟩,⟨Z2878,Z6484,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7472,(R u71 Z363 71)⟩,⟨Z1203,Z5266,Z1203,Z1203⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z5764 u109 109) u117 117),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3198 126),Z6755,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R Z4915 u114 114),Z7639,(R (R Z675 u10 10) u46 46)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5379,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2313,(R (R Z5867 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3551,Z6835,Z3551,Z3551⟩⟩,⟨⟨Z902,(R Z5059 u93 93),(R Z7808 u104 104),Z902⟩,⟨(R u65 Z1698 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6216 u104 104),Z2646,Z2646⟩,⟨Z3786,Z6988,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,Z7185,(R u65 Z26 65)⟩,⟨Z961,Z5085,Z961,Z961⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5517 u93 93) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u36 Z2678 36),Z6296,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z271,Z4254,Z7298,Z271⟩,⟨(R Z1098 u54 54),Z5195,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1973 u104 104),(R Z5640 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4584,(R Z7517 u104 104),(R u74 Z486 74)⟩,⟨Z1228,Z5296,Z1228,Z1228⟩,⟨Z2216,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2216,Z2216⟩,⟨Z3378,Z6779,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4948 u117 117),Z7686,Z758⟩,⟨Z1471,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1471,Z1471⟩,⟨(R (R Z2449 u79 79) u109 109),Z5972,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3644,(R Z6864 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,Z7219,(R u65 Z64 65)⟩,⟨Z980,(R Z5119 u109 109),Z980,Z980⟩,⟨(R u36 Z1822 36),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6380,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z313 7),Z4330,Z7385,(R u7 Z313 7)⟩,⟨(R Z1127 u94 94),(R Z5218 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5714,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4650 u114 114),Z7569,(R Z543 u76 76)⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2247 36),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3452,(R Z6801 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z811,(R Z4977 u93 93),Z7729,Z811⟩,⟨(R Z1578 u63 63),Z5434,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3696,Z6880,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,Z7244,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z5150,Z1006,Z1006⟩,⟨(R u36 Z1838 36),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4366 u63 63) u127 127),Z7454,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5743 u117 117),Z2083,Z2083⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨Z609,Z4724,Z7612,Z609⟩,⟨Z1379,Z5347,Z1379,Z1379⟩,⟨Z2271,(R Z5855 u114 114),Z2271,Z2271⟩,⟨Z3517,Z6820,Z3517,Z3517⟩⟩,⟨⟨Z864,(R (R (R Z5035 u63 63) u109 109) u127 127),Z7785,Z864⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5470,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2623,Z6100,Z2623,Z2623⟩,⟨Z3756,Z6940,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4194,Z7270,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5173,Z1044,Z1044⟩,⟨(R Z1920 u117 117),Z5615,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2897,Z6504,Z2897,Z2897⟩⟩,⟨⟨Z387,(R (R Z4468 u63 63) u127 127),Z7484,Z387⟩,⟨Z1207,(R Z5271 u114 114),Z1207,Z1207⟩,⟨(R u74 Z2169 74),(R (R Z5773 u63 63) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3318,(R Z6759 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4921,Z7656,Z680⟩,⟨(R u28 Z1407 28),(R Z5384 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2386 126),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,Z6848,Z3570,Z3570⟩⟩,⟨⟨(R Z913 u114 114),Z5064,Z7817,(R Z913 u114 114)⟩,⟨(R u65 Z1704 65),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6236,Z2655,Z2655⟩,⟨Z3806,Z7008,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3826,Z7021,(R u1 Z10 1)⟩,⟨Z926,Z5070,Z7832,Z926⟩,⟨(R u36 Z1724 36),(R Z5504 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2664 u123 123),Z6252,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R Z7278 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5180 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1925,Z5623,Z1925,Z1925⟩,⟨Z2905,Z6520,Z2905,Z2905⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4530 u114 114),(R Z7496 u104 104),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1215,(R (R Z5276 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2183,(R Z5779 u117 117),Z2183,Z2183⟩,⟨Z3323,Z6764,Z3323,Z3323⟩⟩,⟨⟨(R Z702 u94 94),(R Z4931 u114 114),(R Z7662 u104 104),(R Z702 u94 94)⟩,⟨(R u28 Z1412 28),(R Z5395 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2394 126),Z5902,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,Z6853,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7197 u104 104),(R u65 Z31 65)⟩,⟨Z969,(R Z5096 u114 114),Z969,Z969⟩,⟨Z1803,(R (R Z5534 u93 93) u109 109),Z1803,Z1803⟩,⟨Z2684,Z6324,Z2684,Z2684⟩⟩,⟨⟨Z292,Z4278,Z7329,Z292⟩,⟨Z1105,Z5201,Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6628,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4602,Z7538,(R (R u74 Z492 74) u76 76)⟩,⟨Z1233,(R Z5303 u117 117),Z1233,Z1233⟩,⟨Z2224,(R (R Z5819 u109 109) u117 117),Z2224,Z2224⟩,⟨Z3388,Z6787,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z776 12),Z4953,(R Z7707 u104 104),(R u12 Z776 12)⟩,⟨(R u62 Z1510 62),(R Z5420 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,Z5996,Z2454,Z2454⟩,⟨Z3653,(R Z6869 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4088,Z7224,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u28 Z985 28),Z5124,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1827 36),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2740 u54 54),Z6404,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R Z7406 u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5225 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2024 u104 104),Z5723,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6692,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4674 u114 114),Z7586,(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1313 u10 10),(R (R Z5332 u93 93) u109 109),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u36 Z2253 36),(R Z5843 u117 117),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3472,Z6806,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z827 1),(R Z4987 u117 117),Z7772,(R u1 Z827 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5442 u63 63) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z6905,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4168 u114 114),Z7259,(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z1017 u92 92),Z5158,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1871,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨Z2858,Z6468,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4392 u93 93) u109 109),Z7459,(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,(R Z6726 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z623,Z4905,Z7621,Z623⟩,⟨(R (R Z1392 u92 92) u123 123),Z5368,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2291 u76 76),(R Z5860 u114 114),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3527,Z6825,Z3527,Z3527⟩⟩,⟨⟨Z882,(R (R Z5050 u63 63) u127 127),Z7792,Z882⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6188,Z2632,Z2632⟩,⟨Z3775,Z6963,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7026,(R u1 Z18 1)⟩,⟨Z943,Z5075,(R Z7843 u104 104),Z943⟩,⟨Z1737,(R Z5510 u93 93),Z1737,Z1737⟩,⟨Z2668,Z6270,Z2668,Z2668⟩⟩,⟨⟨Z262,(R Z4224 u109 109),(R Z7286 u104 104),Z262⟩,⟨Z1077,(R (R Z5186 u63 63) u127 127),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5628 u109 109) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6572,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4548,Z7500,(R u65 Z430 65)⟩,⟨Z1221,(R Z5285 u109 109),Z1221,Z1221⟩,⟨Z2202,Z5786,Z2202,Z2202⟩,⟨Z3335,Z6772,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u63 63) u127 127),Z7672,(R u7 Z714 7)⟩,⟨Z1450,(R (R Z5402 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2403,Z5926,Z2403,Z2403⟩,⟨Z3609,Z6857,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7203,Z35⟩,⟨Z973,(R (R Z5107 u93 93) u109 109),Z973,Z973⟩,⟨(R Z1814 u100 100),(R Z5540 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2699,Z6344,Z2699,Z2699⟩⟩,⟨⟨Z296,Z4308,Z7364,Z296⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6644,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4618 u63 63) u127 127),(R Z7547 u104 104),(R u12 Z499 12)⟩,⟨(R u57 Z1242 57),(R Z5307 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u123 123),(R (R Z5828 u109 109) u117 117),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3437,Z6791,Z3437,Z3437⟩⟩,⟨⟨Z799,(R Z4966 u93 93),Z7717,Z799⟩,⟨(R u62 Z1518 62),(R Z5424 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6006,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3668,Z6873,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4120 u63 63) u127 127),Z7230,(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z5140 u109 109),Z989,Z989⟩,⟨(R u36 Z1831 36),(R Z5570 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2813 126),Z6424,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,Z7428,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5229 u93 93) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2041 36),(R Z5734 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6704,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4693 u117 117),Z7599,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1346 28),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z5847 u117 117),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨Z3493,Z6811,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z847 65),Z5007,(R Z7777 u104 104),(R u65 Z847 65)⟩,⟨Z1608,(R Z5458 u114 114),Z1608,Z1608⟩,⟨(R Z2582 u54 54),Z6068,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3733,Z6911,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4182,Z7263,(R Z190 u100 100)⟩,⟨(R Z1021 u92 92),(R Z5165 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),Z6472,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4405 u93 93) u117 117),Z7466,(R u7 Z344 7)⟩,⟨Z1195,(R (R Z5246 u63 63) u127 127),Z1195,Z1195⟩,⟨(R Z2131 u109 109),(R Z5757 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3183 62),Z6749,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4910,Z7632,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1398 28),Z5375,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2306,(R Z5864 u117 117),Z2306,Z2306⟩,⟨Z3546,Z6832,Z3546,Z3546⟩⟩,⟨⟨Z892,(R (R Z5056 u63 63) u127 127),Z7799,Z892⟩,⟨(R u65 Z1692 65),(R Z5485 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,Z6208,Z2642,Z2642⟩,⟨Z3782,Z6978,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7176,(R u65 Z22 65)⟩,⟨Z950,Z5081,(R Z7848 u104 104),Z950⟩,⟨(R Z1760 u100 100),(R Z5514 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2674 36),Z6284,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z268,(R (R Z4249 u63 63) u127 127),Z7291,Z268⟩,⟨Z1082,Z5190,Z1082,Z1082⟩,⟨Z1969,(R (R Z5637 u63 63) u127 127),Z1969,Z1969⟩,⟨(R (R Z2930 u104 104) u128 128),Z6588,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4566 u114 114),Z7510,(R u74 Z483 74)⟩,⟨Z1225,(R Z5292 u114 114),Z1225,Z1225⟩,⟨Z2210,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2210,Z2210⟩,⟨Z3373,Z6776,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4942,Z7676,(R u7 Z722 7)⟩,⟨Z1464,Z5410,Z1464,Z1464⟩,⟨(R Z2426 u63 63),Z5963,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3620,Z6861,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3914,Z7214,(R u1 Z42 1)⟩,⟨Z977,(R (R (R Z5114 u63 63) u93 93) u127 127),Z977,Z977⟩,⟨(R u36 Z1819 36),(R Z5549 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6360,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4316 u93 93),Z7380,(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),Z5209,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),Z5708,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6660,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z535,(R Z4644 u109 109),Z7562,Z535⟩,⟨(R u121 Z1265 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z5832 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3447,Z6798,Z3447,Z3447⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4973 u93 93) u114 114),Z7721,(R (R Z806 u76 76) u79 79)⟩,⟨Z1554,(R Z5429 u93 93),Z1554,Z1554⟩,⟨(R (R Z2501 u104 104) u128 128),Z6020,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3677,(R Z6877 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,Z7235,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z5145,Z1000,Z1000⟩,⟨(R u36 Z1835 36),(R (R Z5577 u93 93) u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2826,Z6436,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),Z4360,Z7440,(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5233 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2048 36),(R Z5740 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3032 57),Z6717,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,(R Z4716 u117 117),Z7605,Z602⟩,⟨Z1358,(R Z5344 u109 109),Z1358,Z1358⟩,⟨(R u12 Z2261 12),(R (R Z5851 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3501,Z6816,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5028 u63 63) u127 127),(R Z7782 u104 104),(R u65 Z854 65)⟩,⟨(R u28 Z1623 28),Z5462,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2613,Z6088,Z2613,Z2613⟩,⟨Z3750,Z6920,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4187 u63 63) u127 127),(R Z7267 u104 104),Z194⟩,⟨Z1032,(R Z5170 u109 109),Z1032,Z1032⟩,⟨Z1897,(R Z5611 u114 114),Z1897,Z1897⟩,⟨Z2884,Z6488,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z365 71),(R Z4440 u109 109),Z7475,(R u71 Z365 71)⟩,⟨Z1204,(R (R Z5267 u63 63) u127 127),Z1204,Z1204⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z5768 u114 114),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3204 126),Z6756,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),Z4918,Z7641,(R (R Z677 u10 10) u46 46)⟩,⟨(R u28 Z1403 28),Z5380,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2316 u46 46),(R (R Z5868 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3563,Z6836,Z3563,Z3563⟩⟩,⟨⟨Z904,Z5060,(R Z7810 u104 104),Z904⟩,⟨(R u65 Z1700 65),(R Z5494 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6224,Z2649,Z2649⟩,⟨Z3801,Z6990,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,Z7188,(R u65 Z27 65)⟩,⟨Z964,Z5086,Z964,Z964⟩,⟨Z1765,(R Z5518 u93 93),Z1765,Z1765⟩,⟨Z2679,Z6300,Z2679,Z2679⟩⟩,⟨⟨Z287,Z4256,Z7301,Z287⟩,⟨(R Z1100 u54 54),Z5197,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z1974 u104 104),(R Z5641 u114 114),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2940 57),Z6604,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z4588 u63 63) u127 127),Z7518,(R (R u74 Z487 74) u76 76)⟩,⟨Z1229,(R (R Z5297 u63 63) u127 127),Z1229,Z1229⟩,⟨Z2217,(R (R Z5810 u63 63) u127 127),Z2217,Z2217⟩,⟨Z3382,Z6780,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z765 12),Z4949,Z7697,(R u12 Z765 12)⟩,⟨Z1472,Z5415,Z1472,Z1472⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5976,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3645,Z6865,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,Z7220,(R u65 Z65 65)⟩,⟨(R u28 Z981 28),Z5120,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1823 36),(R (R Z5559 u93 93) u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2731,(R Z6384 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z314 7),Z4332,(R Z7390 u104 104),(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),Z5220,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6676 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4654,Z7572,(R (R Z544 u76 76) u79 79)⟩,⟨(R u121 Z1277 121),(R (R Z5326 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2249 12),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3454,Z6802,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7731,(R u1 Z814 1)⟩,⟨(R Z1579 u63 63),(R Z5437 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z6881,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4154,Z7245,Z141⟩,⟨Z1008,(R Z5151 u114 114),Z1008,Z1008⟩,⟨(R u36 Z1839 36),(R (R Z5581 u93 93) u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2849 u63 63),Z6452,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4368 u63 63) u127 127),Z7455,(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5238,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5744,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z6722,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4728 u63 63) u127 127),(R Z7613 u104 104),Z615⟩,⟨Z1384,Z5349,Z1384,Z1384⟩,⟨Z2274,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2274,Z2274⟩,⟨Z3519,Z6821,Z3519,Z3519⟩⟩,⟨⟨Z871,Z5040,(R Z7787 u104 104),Z871⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5471,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2625,Z6172,Z2625,Z2625⟩,⟨Z3759,Z6953,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R Z7273 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5175,Z1046,Z1046⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5616 u63 63) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6508,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4514,Z7488,(R u1 Z398 1)⟩,⟨Z1208,Z5272,Z1208,Z1208⟩,⟨(R u74 Z2171 74),(R (R Z5775 u114 114) u117 117),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z689 74),(R Z4923 u93 93),Z7658,(R u74 Z689 74)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5385,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u126 Z2388 126),(R (R Z5872 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3581,Z6849,Z3581,Z3581⟩⟩,⟨⟨(R Z914 u114 114),(R Z5065 u109 109),Z7822,(R Z914 u114 114)⟩,⟨Z1706,(R Z5499 u117 117),Z1706,Z1706⟩,⟨Z2658,Z6240,Z2658,Z2658⟩,⟨Z3818,Z7010,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R Z7022 u104 104),(R u1 Z15 1)⟩,⟨Z938,Z5071,(R Z7834 u104 104),Z938⟩,⟨(R u36 Z1726 36),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2665 u123 123),Z6260,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z247,Z4220,(R Z7283 u104 104),Z247⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5181 u114 114),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,(R (R Z5624 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2908,Z6524,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R Z4532 u114 114),Z7497,(R u65 Z424 65)⟩,⟨Z1217,(R Z5277 u109 109),Z1217,Z1217⟩,⟨Z2189,(R (R Z5782 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3326,Z6765,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4933 u117 117),Z7665,(R u7 Z707 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2396 u109 109),Z5906,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3593,Z6854,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7198,(R u65 Z32 65)⟩,⟨Z970,Z5100,Z970,Z970⟩,⟨Z1805,(R Z5535 u93 93),Z1805,Z1805⟩,⟨(R u36 Z2685 36),Z6328,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z293,Z4280,Z7337,Z293⟩,⟨Z1106,(R Z5202 u114 114),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6632,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4610,Z7539,Z493⟩,⟨Z1234,Z5304,Z1234,Z1234⟩,⟨Z2230,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2230,Z2230⟩,⟨Z3390,(R Z6788 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z777 12),Z4955,Z7708,(R u12 Z777 12)⟩,⟨(R u62 Z1513 62),(R Z5421 u93 93),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2463,Z5999,Z2463,Z2463⟩,⟨Z3656,Z6870,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4092 u109 109),Z7226,(R u74 (R u65 Z70 65) 74)⟩,⟨Z986,Z5125,Z986,Z986⟩,⟨(R u36 Z1828 36),(R Z5567 u93 93),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2741 u54 54),Z6408,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4346 u114 114),Z7410,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5226 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2033,(R Z5730 u109 109),Z2033,Z2033⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6694,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4682 u114 114),Z7587,(R u12 Z555 12)⟩,⟨(R u74 Z1322 74),(R (R Z5334 u93 93) u114 114),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2254,Z5844,Z2254,Z2254⟩,⟨Z3488,Z6807,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),Z4988,Z7773,(R u65 Z840 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5454,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6052,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3716,Z6906,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z179,Z4171,(R Z7260 u104 104),Z179⟩,⟨(R Z1018 u92 92),Z5162,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1876,Z5598,Z1876,Z1876⟩,⟨(R (R Z2872 u117 117) u127 127),Z6469,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4393 u93 93),Z7460,(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5243 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6727,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,Z4906,(R Z7623 u104 104),Z625⟩,⟨(R Z1393 u123 123),Z5371,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3531,Z6827,Z3531,Z3531⟩⟩,⟨⟨Z885,(R Z5052 u117 117),Z7793,Z885⟩,⟨(R u1 Z1666 1),(R (R Z5480 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,Z6192,Z2634,Z2634⟩,⟨Z3776,Z6965,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7030 u104 104),(R u65 Z19 65)⟩,⟨Z945,Z5078,(R Z7844 u104 104),Z945⟩,⟨Z1743,(R Z5511 u93 93),Z1743,Z1743⟩,⟨(R u36 Z2669 36),Z6272,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z264,(R Z4232 u114 114),Z7287,Z264⟩,⟨Z1078,(R Z5187 u117 117),Z1078,Z1078⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2926 u128 128),Z6576,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4552 u63 63) u127 127),Z7506,(R u74 Z472 74)⟩,⟨Z1222,(R (R Z5288 u109 109) u117 117),Z1222,Z1222⟩,⟨Z2206,(R (R Z5787 u63 63) u127 127),Z2206,Z2206⟩,⟨Z3337,Z6773,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4938 u93 93),(R Z7673 u104 104),(R u7 Z716 7)⟩,⟨Z1455,(R Z5403 u114 114),Z1455,Z1455⟩,⟨Z2408,Z5930,Z2408,Z2408⟩,⟨Z3610,(R Z6858 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7204,(R u1 Z36 1)⟩,⟨Z974,(R (R Z5111 u93 93) u117 117),Z974,Z974⟩,⟨(R Z1815 u100 100),(R Z5544 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2701,Z6348,Z2701,Z2701⟩⟩,⟨⟨Z297,(R (R Z4310 u63 63) u127 127),Z7367,Z297⟩,⟨Z1115,Z5206,Z1115,Z1115⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6648,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4624 u109 109),Z7550,(R u12 Z500 12)⟩,⟨(R u57 Z1248 57),(R Z5308 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u123 123),(R Z5829 u109 109),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3443,Z6793,Z3443,Z3443⟩⟩,⟨⟨Z800,(R Z4968 u93 93),(R Z7718 u104 104),Z800⟩,⟨(R u62 Z1519 62),(R (R Z5425 u93 93) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2481,Z6008,Z2481,Z2481⟩,⟨Z3670,(R Z6874 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4124,Z7232,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z990 28),Z5141,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1832 36),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2818 126),Z6428,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4354 u117 117),Z7433,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5230 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2042 36),Z5736,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4707 u63 63) u127 127),Z7601,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1347 28),Z5341,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u12 Z2258 12),(R Z5848 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3496,Z6812,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z849 65),(R Z5008 u117 117),Z7778,(R u65 Z849 65)⟩,⟨(R u28 Z1611 28),Z5459,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2584,Z6076,Z2584,Z2584⟩,⟨Z3735,(R Z6912 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4184,Z7264,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),(R (R Z5166 u109 109) u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1893,(R (R Z5607 u63 63) u127 127),Z1893,Z1893⟩,⟨(R Z2876 u127 127),(R Z6476 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4408 u93 93) u117 117),Z7468,(R u71 Z361 71)⟩,⟨Z1197,Z5258,Z1197,Z1197⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6750,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z652,(R Z4913 u109 109),Z7636,Z652⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5376 u114 114),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2308,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2308,Z2308⟩,⟨Z3547,Z6833,Z3547,Z3547⟩⟩,⟨⟨Z895,Z5057,Z7801,Z895⟩,⟨(R u65 Z1694 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6212,Z2643,Z2643⟩,⟨Z3783,Z6980,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7179,(R u65 Z23 65)⟩,⟨Z952,(R Z5082 u114 114),Z7849,Z952⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5515 u93 93) u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u36 Z2676 36),Z6288,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z269,(R (R Z4250 u63 63) u127 127),Z7294,Z269⟩,⟨Z1087,(R (R Z5191 u63 63) u127 127),Z1087,Z1087⟩,⟨(R Z1971 u104 104),(R Z5638 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2933 57),Z6592,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4570,Z7514,(R u74 Z484 74)⟩,⟨Z1226,(R Z5294 u117 117),Z1226,Z1226⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨Z3375,Z6777,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4943,Z7677,(R u7 Z723 7)⟩,⟨Z1469,(R (R Z5411 u63 63) u127 127),Z1469,Z1469⟩,⟨(R Z2427 u63 63),Z5964,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3641,Z6862,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,Z7215,(R u65 Z62 65)⟩,⟨(R u28 Z978 28),Z5117,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1820 36),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6368,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z308 7),Z4326,(R Z7383 u104 104),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5212,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z5712,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7565,(R (R Z540 u76 76) u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2244 36),(R (R Z5833 u109 109) u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3449,Z6799,Z3449,Z3449⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4975 u93 93) u117 117),(R Z7723 u104 104),(R (R Z807 u76 76) u79 79)⟩,⟨Z1574,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1574,Z1574⟩,⟨(R (R Z2504 u104 104) u128 128),Z6024,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3689,Z6878,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,Z7239,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z5146,Z1002,Z1002⟩,⟨(R u36 Z1836 36),(R Z5578 u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2829,Z6440,Z2829,Z2829⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4362,Z7443,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2049 36),(R Z5741 u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3033 57),Z6718,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z603,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7607 u104 104),Z603⟩,⟨Z1359,Z5345,Z1359,Z1359⟩,⟨(R u36 (R u12 Z2262 12) 36),(R (R Z5852 u63 63) u127 127),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨Z3503,Z6817,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R Z5031 u109 109),Z7783,(R u65 Z856 65)⟩,⟨Z1640,(R (R Z5463 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2619,Z6092,Z2619,Z2619⟩,⟨Z3752,Z6925,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4188 u63 63) u127 127),Z7268,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1038,Z1038⟩,⟨Z1898,(R Z5613 u117 117),Z1898,Z1898⟩,⟨Z2885,Z6492,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),Z4464,Z7476,(R u71 Z366 71)⟩,⟨Z1205,Z5268,Z1205,Z1205⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z5770 u117 117),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u126 Z3207 126),Z6757,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),Z4919,Z7652,(R (R Z678 u10 10) u46 46)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R (R Z5381 u63 63) u127 127),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R Z2318 u46 46),(R Z5869 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3566,Z6837,Z3566,Z3566⟩⟩,⟨⟨Z907,Z5062,Z7813,Z907⟩,⟨(R u65 Z1701 65),(R (R Z5495 u114 114) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6228,Z2651,Z2651⟩,⟨Z3803,Z7001,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,Z7193,(R u65 Z28 65)⟩,⟨Z966,(R (R Z5087 u63 63) u127 127),Z966,Z966⟩,⟨(R u36 Z1773 36),(R Z5519 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2680 36),Z6304,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z288,(R Z4260 u93 93),Z7308,Z288⟩,⟨(R Z1101 u54 54),Z5198,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1975,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z6612 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4592 u109 109),Z7519,(R (R u74 Z488 74) u76 76)⟩,⟨Z1230,(R Z5300 u114 114),Z1230,Z1230⟩,⟨Z2219,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2219,Z2219⟩,⟨Z3384,Z6784,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z770 12),Z4950,Z7699,(R u12 Z770 12)⟩,⟨(R u62 Z1504 62),(R (R Z5416 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5980,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3647,Z6866,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4064,Z7221,(R u74 (R u65 Z66 65) 74)⟩,⟨Z982,(R Z5121 u114 114),Z982,Z982⟩,⟨(R u36 Z1824 36),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2732,Z6392,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z315 7),Z4334,Z7398,(R u7 Z315 7)⟩,⟨Z1129,(R (R Z5221 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6680 u104 104),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R Z545 u79 79),Z4668,Z7576,(R Z545 u79 79)⟩,⟨Z1288,(R Z5327 u93 93),Z1288,Z1288⟩,⟨(R u36 Z2250 36),(R Z5840 u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3456,Z6803,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),Z4981,Z7769,(R u1 Z817 1)⟩,⟨Z1584,(R Z5439 u117 117),Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z6041,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z6882,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4160 u109 109),Z7247,(R u36 (R u12 Z156 12) 36)⟩,⟨Z1009,Z5154,Z1009,Z1009⟩,⟨(R u36 Z1842 36),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2850 u63 63),Z6457,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4377 u93 93),(R Z7456 u104 104),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5239 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z6723,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z618,(R (R Z4730 u63 63) u127 127),Z7614,Z618⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z5351 u63 63) u127 127),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2280,(R (R Z5857 u114 114) u117 117),Z2280,Z2280⟩,⟨Z3521,Z6822,Z3521,Z3521⟩⟩,⟨⟨Z875,(R (R Z5041 u63 63) u127 127),(R Z7789 u104 104),Z875⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5472 u63 63) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,Z6176,Z2626,Z2626⟩,⟨Z3760,(R Z6954 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4200 u93 93),Z7274,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R (R Z5177 u63 63) u127 127),Z1047,Z1047⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5619 u114 114),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6510,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4516,Z7489,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1209,(R Z5273 u117 117),Z1209,Z1209⟩,⟨(R u74 Z2175 74),(R Z5776 u114 114),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3320,Z6761,Z3320,Z3320⟩⟩,⟨⟨(R u74 Z691 74),Z4924,Z7659,(R u74 Z691 74)⟩,⟨(R u28 Z1409 28),(R (R Z5389 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2390 126),Z5874,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3582,Z6850,Z3582,Z3582⟩⟩,⟨⟨(R Z915 u114 114),Z5066,(R Z7823 u104 104),(R Z915 u114 114)⟩,⟨Z1712,Z5500,Z1712,Z1712⟩,⟨(R Z2660 u123 123),Z6244,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3821,Z7015,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39799 ok39799)
