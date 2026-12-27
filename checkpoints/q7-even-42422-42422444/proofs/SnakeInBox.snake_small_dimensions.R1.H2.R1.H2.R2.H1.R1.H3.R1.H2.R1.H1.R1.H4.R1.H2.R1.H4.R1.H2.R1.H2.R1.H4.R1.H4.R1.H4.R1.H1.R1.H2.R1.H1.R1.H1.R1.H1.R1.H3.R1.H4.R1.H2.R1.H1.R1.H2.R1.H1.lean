import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 9150395800859894513704) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 1008911876358930496) (lf 15503843527) (lf 15503843527)) (node (lf 1630361895557480490) (lf 138004279984176) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 221195) (lf 1116987274648551468) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 100067101671468) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 137998105485324) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 134706148212846) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1117004866834595916) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 8265006135112823734324) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967054487) (lf 1130525561656688652) (lf 14967054487) (lf 14967054487)) (node (lf 3260687) (lf 1044931879968833548) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 954863187030343708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584834534455804051482) (lf 1008922876978135124) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585320401457315920) (lf 1130507971080994852) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424585) (lf 1044949475510583358) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597573) (lf 100066028216348) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1116985074618155048) (lf 99517413499043) (lf 99517413499043)) (node (lf 50033081294923) (lf 8486511192379956658252) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108085478) (lf 1103512763341062206) (lf 16108085478) (lf 16108085478))) (node (node (lf 95118293049477) (lf 98965375451188) (lf 95118293049477) (lf 95118293049477)) (node (lf 11544125602) (lf 8265006130714777223212) (lf 11544125602) (lf 11544125602)) (node (lf 6510223437) (lf 1130485978969063432) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 1117015861950873696) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080969475564863632) (lf 8486457135990288580660) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8120967257) (lf 1103500665894404116) (lf 8120967257) (lf 8120967257)) (node (lf 3391773) (lf 7969930273233320935450) (lf 3391773) (lf 3391773))) (node (node (lf 10537361549) (lf 8265006121918684200988) (lf 10537361549) (lf 10537361549)) (node (lf 11732417495893935505438) (lf 12214681700) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1103478676869480486) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 1044957172628963398) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630585349) (lf 100066832744459) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8486484150990983086120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1035944469642133588) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132506789224625) (lf 1130517868967493702) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 385055) (lf 119858982346842) (lf 385055) (lf 385055)) (node (lf 11068316686594672459788) (lf 9150593961442522431532) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8855446076609906966672) (lf 1103492968507588616) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986864191) (lf 7674737322161552801800) (lf 7986864191) (lf 7986864191))) (node (node (lf 7822230220957683957892) (lf 819747501627473948) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025196665124454420) (lf 1035926877456089140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558297154224275482) (lf 1103490770423824406) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 1044939578295173158) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 1008892085149630492) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1116998268757737530) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1103512761730449446) (lf 61029808136231) (lf 61029808136231)) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 1116985074618007563) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 9150666016837537234984) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 8855473106447699329120) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 1130522267685158992) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 116557561364538) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 1035927981933772852) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1130488178260787212) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 7231790286609372577804) (lf 3416479) (lf 3416479))) (node (node (lf 10134659209) (lf 774704904928591900) (lf 10134659209) (lf 10134659209)) (node (lf 4362510377) (lf 954868686333313088) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 1103489671180615706) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 7969903260431649685546) (lf 3391803) (lf 3391803))) (node (node (lf 1843345) (lf 8043555127638289121320) (lf 1843345) (lf 1843345)) (node (lf 6778626117) (lf 131948912394298) (lf 6778626117) (lf 6778626117)) (node (lf 9076870067985174806694) (lf 134705745051690) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)))) (node (node (node (node (lf 286727) (lf 3441021) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 954863187835650088) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 1080969471202197568) (lf 4765294601) (lf 4765294601)) (node (lf 131957301805228) (lf 1130511271360757822) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1269899) (lf 100067638861876) (lf 1269899) (lf 1269899)) (node (lf 1044931881915941000) (lf 918828887084318764) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448523) (lf 138000118751274) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 7305577260705321746440) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 116557561544788) (lf 5570256915) (lf 5570256915)) (node (lf 97318390276241) (lf 8855301945472603127860) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966907031) (lf 1130485979774369812) (lf 14966907031) (lf 14966907031)) (node (lf 3195157) (lf 7969687075554907602964) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 1080963976596946972) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124085) (lf 1080980471016194132) (lf 4094124085) (lf 4094124085)) (node (lf 123710025212113) (lf 1130512369127571492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 1008892084880637959) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 864783494143279144) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 112157300392012) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1130514570298343492) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 1116991671687872519) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11476942986) (lf 8855301941074556616748) (lf 11476942986) (lf 11476942986)) (node (lf 7584096337) (lf 1130493675550572552) (lf 7584096337) (lf 7584096337)) (node (lf 136905708437720) (lf 7674638242969750470664) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14295408787) (lf 131950455947364) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 8265123228703135580212) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 1130534358286712852) (lf 16711950553) (lf 16711950553)) (node (lf 3178789) (lf 7674593222366639472676) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 12886466718) (lf 1117019163639873638) (lf 12886466718) (lf 12886466718)) (node (lf 55531981545509) (lf 1103489671985922086) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 1071984268622544976) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 981877086803935272) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 1008898682219397160) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 9150666041026793046100) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367650955440) (lf 134705745281094) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187979) (lf 12214919268) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 8855473077860397006892) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652350) (lf 7969930263337716285448) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 152834129715218) (lf 756690506016423964) (lf 152834129715218) (lf 152834129715218)) (node (lf 1098977826827436180) (lf 9150666023434607001652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 1130517865746268182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178801) (lf 1044946175365038118) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 116554944118842) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012120989734) (lf 1103486373719425066) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408231))) (node (node (node (lf 581639) (lf 94561892663303) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 7527082324569524437036) (lf 3288670217) (lf 3288670217)) (node (lf 8117504253868195217548) (lf 9150666047623862812768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056439) (lf 138004280246352) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 7114014727) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 864790088797077556) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 1130496974353940492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 7969660049559096819724) (lf 3178761) (lf 3178761))) (node (node (lf 14563860617) (lf 7084360458003596869660) (lf 14563860617) (lf 14563860617)) (node (lf 171528109326376) (lf 1035933479626129472) (lf 171528109326376) (lf 171528109326376)) (node (lf 1826911) (lf 1130517866014703642) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 7305793463174249873470) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 774711501998358568) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 918839883811356736) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 1103489672657010736) (lf 136905372803241) (lf 136905372803241)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 100066833285160) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352517) (lf 9150620994035402981440) (lf 5973352517) (lf 5973352517)) (node (lf 7584211047) (lf 1130514569895690302) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740152582149) (lf 918833289090400308) (lf 24740152582149) (lf 24740152582149)) (node (lf 58827831877675) (lf 94564711350316) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 138002668888144) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7969687068957837836296) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8265060178308352278580) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 1130496974890811412) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227927) (lf 7674728321559367811092) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 954848888547131420) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362575917) (lf 119858982109274) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 1103500666968145956) (lf 15101305041) (lf 15101305041)) (node (lf 3342667) (lf 1044949475913236548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 1335443) (lf 1335443)) (node (lf 810740302977712260) (lf 8265060171711282511912) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723467824) (lf 1130522266879852612) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 139275) (lf 12214919226) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 954857685714108460) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 1130496974085505032) (lf 132505178595533) (lf 132505178595533)) (node (lf 25502318652) (lf 7674701293364533772296) (lf 25502318652) (lf 25502318652))) (node (node (lf 12147990677) (lf 1117019160485757030) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 8486511179185817124916) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 1103473178237517846) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 8855355975473992138780) (lf 4228112407) (lf 4228112407)) (node (lf 4362592317) (lf 918839882200645690) (lf 4362592317) (lf 4362592317)) (node (lf 13134604253569890156580) (lf 1130514568285077542) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 92365687947275) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999046) (lf 92366091092008) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1495239061920055308) (lf 1117012562409193562) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974947) (lf 1103496271471706186) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 126456052146278) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 9150666019036560490540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 138004279656456) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1071984263790706696) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 6641602571436743295004) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 119858981978170) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 138004279771158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326257) (lf 7969786166841337839658) (lf 3326257) (lf 3326257))) (node (node (lf 1843359) (lf 1035913683316555804) (lf 1843359) (lf 1843359)) (node (lf 14161600707) (lf 1035947767908483130) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1103490771766001706) (lf 128108608413863) (lf 128108608413863)) (lf 3391851))) (node (node (node (lf 1630343) (lf 981879282806915079) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 810742497637990444) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 131948912394340) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056419) (lf 134705745428568) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 136348770959418) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 98962757861428) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 1103490769752735756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 7969687071156861091852) (lf 3293449) (lf 3293449))) (node (node (lf 1777801) (lf 810733701544968220) (lf 1777801) (lf 1777801)) (node (lf 1405189058732654632) (lf 954875283403079756) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6376087583) (lf 134705744920602) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 8781532989073698357310) (lf 3522881) (lf 3522881))) (node (node (lf 3422904355) (lf 810740295796162600) (lf 3422904355) (lf 3422904355)) (node (lf 116561454579844) (lf 954868680830386240) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355080093864) (lf 1130514568956166192) (lf 136355080093864) (lf 136355080093864)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 981877083783774248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061658427460) (lf 8265096220299510841420) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7449960527) (lf 1130522266477199422) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017446539126980612) (lf 981883683873701940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1116987273641410604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1130480481410842632) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 7674584199774221926408) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 119856096428122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 8855355988668131672116) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1103490770289606676) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 1044926383350136858) (lf 3195163) (lf 3195163))) (node (node (lf 1279055281468424212) (lf 1080949679992553500) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094009373) (lf 123157516992608) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 138004279885860) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 1044946177512521798) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 774711504212951080) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 8265096200508301541416) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410282221763) (lf 1008922871877861460) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507191877809) (lf 1103512763743715396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 105565331218496) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 981879283881033772) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 1130507969201946632) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007261) (lf 7305793433487435923464) (lf 2007261) (lf 2007261))) (node (node (lf 14295670933) (lf 1117024658043895920) (lf 14295670933) (lf 14295670933)) (node (lf 4094074917) (lf 1035926877187637300) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905947) (lf 1130500273559961622) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408169) (lf 1044928583178731558) (lf 3408169) (lf 3408169))) (node (node (lf 1302679) (lf 954848890023739420) (lf 1302679) (lf 1302679)) (node (lf 12953575601) (lf 105559827677242) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365607) (lf 1130522264866586662) (lf 61029808365607) (lf 61029808365607)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 92368037298216) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 8855473075661373751336) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 1117012562409242714) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1130525565817438282) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 131953610285168) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 954863188640956468) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1103463281961631756) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 1499287) (lf 7527046286976412385308) (lf 1499287) (lf 1499287)) (node (lf 1107989974220161174) (lf 12214681658) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853149) (lf 1130496975293464602) (lf 14832853149) (lf 14832853149)) (node (lf 3211577) (lf 1044939578563608618) (lf 3211577) (lf 3211577))) (node (node (lf 1843357) (lf 6641602578033813061672) (lf 1843357) (lf 1843357)) (node (lf 8338874188302428700867) (lf 136347495727162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1130517867088445482) (lf 135805189808295) (lf 135805189808295)) (lf 3244399))) (node (node (node (lf 11342520453) (lf 1035922481624170540) (lf 11342520453) (lf 11342520453)) (node (lf 97318121808009) (lf 100067101327404) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 134705745477726) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 1116998270033264704) (lf 1450129) (lf 1450129)) (node (lf 62126769446929) (lf 1116991671687921716) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834291348) (lf 1130517865075179532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 7674611223571009454092) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115739) (lf 1035940076695896140) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 1130494776941264932) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 8781541996272953114686) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 8264952085320225423400) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 981890278594658368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 1130522265537675312) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 100066832891944) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 1103512762401538096) (lf 16175177933) (lf 16175177933))) (node (node (lf 352267) (lf 1116987274916986924) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 100067101720620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 137999045009434) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 138004683096174) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 1117004867103031372) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 864790091213045812) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16577667271) (lf 134705744805900) (lf 16577667271) (lf 16577667271)) (node (lf 3293455) (lf 7231979437793722482700) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957988797898440714) (lf 1008906382558887964) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11584834534455803985946) (lf 116560447176788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 193520556818520) (lf 1103489671851704356) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457353) (lf 8781587032269226901566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 100066028249116) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 7527136365566029725736) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829174317131) (lf 8855446073854818779212) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235982) (lf 1130534361105285182) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552835717) (lf 1035926879402246196) (lf 112711552835717) (lf 112711552835717)) (node (lf 94569476931722) (lf 864785693166534700) (lf 94569476931722) (lf 94569476931722)) (node (lf 7583965261) (lf 1103466580228128776) (lf 7583965261) (lf 7583965261)) (node (lf 8121147481) (lf 7674593206973476683784) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801187861) (lf 1117015862219309152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564830864) (lf 954862084163272756) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272277) (lf 1130525562193559572) (lf 15101272277) (lf 15101272277)) (node (lf 3440925) (lf 8781623041275036631066) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 864776897073512476) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 131953610063972) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 1071984267951456326) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 100066833555496) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707747) (lf 981877084857778216) (lf 100616656707747) (lf 100616656707747)) (node (lf 981896882577490058) (lf 9150621005030519259220) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1085498367919587536) (lf 1103500669249847366) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 647199) (lf 119858982379610) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 1035922479141126188) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 1130514566271811592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986733119) (lf 7969885227341442498568) (lf 7986733119) (lf 7986733119))) (node (node (lf 1237015) (lf 756690503197851676) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9150620987438333214772) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 1130512368188047382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 7305793449980110340134) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 981896874993221690) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219142) (lf 1130534359494672422) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506533))) (node (node (node (lf 73735) (lf 1116985075893731368) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 819754099771080748) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 1103503968455868496) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 119855827861562) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 100067638591540) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 1130493675819008012) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 9150359765465805717532) (lf 14563860629) (lf 14563860629)) (node (lf 8120705077) (lf 981890284097585216) (lf 8120705077) (lf 8120705077)) (node (lf 14832803997) (lf 1130511268944838682) (lf 14832803997) (lf 14832803997)) (node (lf 3473723) (lf 1071984266072408106) (lf 3473723) (lf 3473723))) (node (node (lf 1843393) (lf 8264916056523206393896) (lf 1843393) (lf 1843393)) (node (lf 6778691653) (lf 136347495776314) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803303) (lf 138004279935018) (lf 136905372803303) (lf 136905372803303)) (lf 3408241)))) (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 981884785599922216) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352519) (lf 1116998268758032448) (lf 5973352519) (lf 5973352519)) (node (lf 1957999) (lf 1103490773108179006) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 98965375107124) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 954857684640153644) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 138000521404464) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 7674512142180183867400) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1080980468130512980) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 9150449850652492824628) (lf 132503030833321) (lf 132503030833321)) (node (lf 16577519767) (lf 1130488178797658132) (lf 16577519767) (lf 16577519767)) (node (lf 3227925) (lf 7969759133148945661972) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 1116992773615976476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4094124077) (lf 1117009268035223636) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179345) (lf 1130514568150859812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 1044943978355015748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 864783494545932328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979607107) (lf 1117004865827799116) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1103496271069052996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 1116991672695062580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1103473177297993736) (lf 6510223377) (lf 6510223377)) (node (lf 1121531563521933528) (lf 1044931879700398088) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99516339626131) (lf 136348502524004) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 981883681524891700) (lf 12282405043) (lf 12282405043)) (node (lf 1843417) (lf 1130488178931875862) (lf 1843417) (lf 1843417)) (node (lf 3195173) (lf 1044926384021225508) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 8265060165114212745244) (lf 2080595991) (lf 2080595991)) (node (lf 105565935550622) (lf 131953610063978) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603345245797105732) (lf 1130511269750145062) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 981877087072370728) (lf 4630683653) (lf 4630683653)) (node (lf 819747502366670982) (lf 1008898682622050344) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 1008926170412744794) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085497268139327664) (lf 138004280164422) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187975) (lf 12214632459) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 1103503963624030216) (lf 5704933443) (lf 5704933443)) (node (lf 210014640521278) (lf 1044949471886704648) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 152833659912198) (lf 756690506419077148) (lf 152833659912198) (lf 152833659912198)) (node (lf 134152566636692) (lf 105565330604090) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956933029675162) (lf 1103500666028621846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211569) (lf 1044949473899970598) (lf 3211569) (lf 3211569))) (node (node (lf 1302685) (lf 85769021325340) (lf 1302685) (lf 1302685)) (node (lf 14161584323) (lf 1117009263874179130) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 1130507971483648042) (lf 128108608643271) (lf 128108608643271)) (lf 3424615))) (node (node (node (lf 1122439) (lf 94567328596012) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 7822230229749414133804) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8707800064226900869260) (lf 126450951569508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023651) (lf 1103512764549021776) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 9060565050) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 918833285130829876) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 1130500272888872972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 8191020978444014092300) (lf 3211529) (lf 3211529))) (node (node (lf 1220745) (lf 7527082315773431414812) (lf 1220745) (lf 1220745)) (node (lf 171531867521076) (lf 105565330948160) (lf 171531867521076) (lf 171531867521076)) (node (lf 6510338139) (lf 1103500666297057306) (lf 6510338139) (lf 6510338139)) (node (lf 3277119) (lf 7453367415764194721854) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 8855211866882985787432) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366530) (lf 8486421113790339317824) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880550) (lf 1130511270421233712) (lf 136355549880550) (lf 136355549880550)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 1080963977402253352) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436383241) (lf 1080969471202246720) (lf 5436383241) (lf 5436383241)) (node (lf 7584211023) (lf 1103496270666399806) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 918833285130780683) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831894059) (lf 1035922479140782124) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 138003608412254) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 1044919785072312328) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 1035947770391609434) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 918833286741590068) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108004269683425430) (lf 1130500273425743892) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3277079) (lf 7674737328758622568468) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1008892084880883740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362575901) (lf 1080983769551077466) (lf 4362575901) (lf 4362575901)) (node (lf 15101272273) (lf 1103503965503078436) (lf 15101272273) (lf 15101272273)) (node (lf 3391821) (lf 1044953873959813188) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 918826689671823400) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 981901274113589332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 1103503967650562116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 139271) (lf 12214951994) (lf 139271) (lf 139271)) (node (lf 33538124898341) (lf 9150539918246993887276) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353743) (lf 1103478674856214536) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056429) (lf 7969849198544423469064) (lf 2056429) (lf 2056429))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 1008905279691817012) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1130494776001740822) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 1044931881579446308) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 9150503880653881835548) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 954868679756480570) (lf 4362592305) (lf 4362592305)) (node (lf 1603345245796859940) (lf 1103496269055787046) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 92368305684520) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1080956277062664232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 1035947768177016922) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1130517869235929162) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 12214919274) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907596) (lf 100067638198324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 1103512759717183496) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 5534689831825006821388) (lf 3219847) (lf 3219847))) (node (node (lf 1237139) (lf 819749700650762268) (lf 1237139) (lf 1237139)) (node (lf 135802505322663) (lf 123157516910650) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 1130534358420930582) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 1044931881982099498) (lf 3391797) (lf 3391797))) (node (node (lf 15101075615) (lf 8855473069064303984668) (lf 15101075615) (lf 15101075615)) (node (lf 15235342531) (lf 119853881704506) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1130512369530224682) (lf 131407143526599) (lf 131407143526599)) (lf 3441003))) (node (node (node (lf 1122313) (lf 981879285827190828) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 8486313016404165951532) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 136347495776356) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 138004280311896) (lf 2056403) (lf 2056403))) (node (node (lf 1187977) (lf 918839886428602432) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 1035926877187293236) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 1130512367516958732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 7969732107153134878732) (lf 3178765) (lf 3178765))) (node (node (lf 118757323341960) (lf 8486313007608072929308) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638710399019) (lf 981896881167351884) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321435) (lf 138004279803930) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567))) (node (node (lf 6644129827) (lf 7527082322370501181480) (lf 6644129827) (lf 6644129827)) (node (lf 954875284410613892) (lf 8486457142587358347328) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1117024664621465768) (lf 1103496269726875696) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 92365688094760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477224662940811272) (lf 8486457149184428113996) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 110620845065368920025317422) (lf 1130525565012131902) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1008905281906409524) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 7527136367765052981292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 1044925282630533128) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1117012563415990362) (lf 1220629) (lf 1220629)) (node (lf 864788446778294416) (lf 9150503893848021368884) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510288981) (lf 1130514567077117972) (lf 6510288981) (lf 6510288981)) (node (lf 3244315) (lf 7969759136447480545306) (lf 3244315) (lf 3244315))) (node (node (lf 1279055281468424204) (lf 1116978477548388380) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564735) (lf 1080987068085960800) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1103512761596231716) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 7969930297422576746566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 810740300963545128) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 954855486690852904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 9150593983432754987092) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507057856721) (lf 1130534361507938372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253963) (lf 112162400985164) (lf 253963) (lf 253963)) (node (lf 11068316686594672508964) (lf 9150566939844758159404) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080987069898670284) (lf 1103489669972656136) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1941725) (lf 7674728314962298044424) (lf 1941725) (lf 1941725))) (node (node (lf 99516339626117) (lf 1117024658312331376) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074901) (lf 98963160858676) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 1103486372377247766) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 8855392004271011168284) (lf 1564831) (lf 1564831)) (node (lf 12953567408) (lf 1035933474257109050) (lf 12953567408) (lf 12953567408)) (node (lf 56631493189671) (lf 1130525563401519142) (lf 56631493189671) (lf 56631493189671)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 92368305733672) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 9150620980841263448104) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 1080987063388242016) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 138004280197194) (lf 679987) (lf 679987))) (node (node (lf 927828394321723526) (lf 136351656763512) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3288719399) (lf 981884786405228596) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1130484879725854732) (lf 1728659) (lf 1728659)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 7822194192156302082076) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 131953610063930) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 1130500273828397082) (lf 15101305045) (lf 15101305045)) (node (lf 3277113) (lf 8781505956480817807402) (lf 3277113) (lf 3277113))) (node (node (lf 12953297041) (lf 819749701456068648) (lf 12953297041) (lf 12953297041)) (node (lf 1613893) (lf 126450951569466) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1103500667370799146) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391))) (node (node (node (lf 11342585993) (lf 94567328989228) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289445) (lf 864791195556511788) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 9150666050922397696102) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 138004280361054) (lf 1728691) (lf 1728691))) (node (node (lf 1712273) (lf 981896878281670732) (lf 1712273) (lf 1712273)) (node (lf 91880723694654925561987088) (lf 7527136372163099492404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564352199) (lf 1103500665357533196) (lf 14564352199) (lf 14564352199)) (node (lf 3162383) (lf 7969759128750899150860) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 100066027585564) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 112162400714828) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 1130496975964553252) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 7969903271426765963326) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 810740298614734888) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 8486484164185122619456) (lf 13893165251) (lf 13893165251)) (node (lf 58830516477995) (lf 1103503966308384816) (lf 58830516477995) (lf 58830516477995)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 864791195288076328) (lf 15235113123) (lf 15235113123)) (node (lf 5436399685) (lf 9150593972437638709312) (lf 5436399685) (lf 5436399685)) (node (lf 16175177901) (lf 1130534360165761072) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 100067638829108) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 1116992774689718316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 137999716098084) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 5460866824533992112136) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 116557561495636) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645356941328) (lf 8486367063997741006900) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14564253847) (lf 138004279689228) (lf 14564253847) (lf 14564253847)) (node (lf 3326223) (lf 7674701295563557027852) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 100066027929628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584825526706189451290) (lf 1035944474742407252) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 193520556818512) (lf 1130511269615927332) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490121) (lf 1071984267414585406) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 918820090991050759) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 7822284270745919422504) (lf 95119098552453) (lf 95119098552453)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085454) (lf 1103490773510832196) (lf 16108085454) (lf 16108085454))) (node (node (lf 112711552966797) (lf 98965107064884) (lf 112711552966797) (lf 112711552966797)) (node (lf 11544125578) (lf 8486367059599694495788) (lf 11544125578) (lf 11544125578)) (node (lf 5436448785) (lf 1130488177992351752) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264583256) (lf 1044926382142177288) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836931262867980292) (lf 126452897726564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 134705744871444) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 1071984264998666266) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 8486367050803601473564) (lf 10537312397) (lf 10537312397)) (node (lf 105565935550622) (lf 136351656640612) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 1103486373450989606) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 1044949476315889738) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 864783496760524840) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774371) (lf 8855419032465845207080) (lf 127004935774371) (lf 127004935774371)) (node (lf 981897982089117834) (lf 1080980466318524500) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919587504) (lf 1130522267014070342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 647215) (lf 123157517230176) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 1116987273641754668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 1103496267042521096) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7449862207) (lf 1044943974328483848) (lf 7449862207) (lf 7449862207))) (node (node (lf 1252017190627065862) (lf 7527028272577902870556) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566751396) (lf 1080962874132480052) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066955) (lf 1130514567211335702) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 7674728331454972461094) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 1008892085552283676) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 112157300195386) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012121219110) (lf 1130500274902138922) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539301))) (node (node (node (lf 188423) (lf 810742500255236140) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 810742494819418156) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 1080987063388291168) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 1130525566220091472) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 119856096297018) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1080963978207559732) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1103473177566429196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 1237129) (lf 819754098697338908) (lf 1237129) (lf 1237129)) (node (lf 8120606761) (lf 1008911881861857344) (lf 8120606761) (lf 8120606761)) (node (lf 14832738461) (lf 1130512368456482842) (lf 14832738461) (lf 14832738461)) (node (lf 3522875) (lf 7231979457584931782704) (lf 3522875) (lf 3522875))) (node (node (lf 15101075601) (lf 774711501595705384) (lf 15101075601) (lf 15101075601)) (node (lf 55531042086981) (lf 7822338327135587500096) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 1130534359763107882) (lf 132506789404841) (lf 132506789404841)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 1008906383364194344) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 1035933474525855808) (lf 5436399625) (lf 5436399625)) (node (lf 62129856929895) (lf 1130512370872401982) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 864790093830291508) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 981879282807029804) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966989007) (lf 138001460928574) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 6272568599774962565128) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 7822338320538517733428) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060294) (lf 1103472078591655956) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3162391) (lf 7231979442191768993812) (lf 3162391) (lf 3162391))) (node (node (lf 8043492070650799079562) (lf 864776894657544220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124061) (lf 119858982060122) (lf 4094124061) (lf 4094124061)) (node (lf 15101321433) (lf 1103496268921569316) (lf 15101321433) (lf 15101321433)) (node (lf 3260747) (lf 1044946177378304068) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 1008892087766876188) (lf 1335435) (lf 1335435)) (node (lf 810742502202319010) (lf 9150449844055423057960) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99739700883462732043010058) (lf 1035940071595622476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723713616) (lf 1130517868833275972) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7527046286980976582794) (lf 1116991672963498036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 1130494775062216712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905574121688) (lf 7231979435594699227144) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117110136283283) (lf 136348770959460) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 981883681927544884) (lf 12148170915) (lf 12148170915)) (node (lf 2040025) (lf 1103472078725873686) (lf 2040025) (lf 2040025)) (node (lf 3162407) (lf 7969759141945038684196) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 918820092602056732) (lf 4228112411) (lf 4228112411)) (node (lf 12819284126) (lf 136351656640618) (lf 12819284126) (lf 12819284126)) (node (lf 1603345245797105700) (lf 1103490771497566246) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 92365687947271) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 8855446054063609479208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 1103512763877933126) (lf 974965) (lf 974965))) (node (node (lf 1302673) (lf 12214952036) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 1080958476085968940) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 1130525561388253192) (lf 5704933395) (lf 5704933395)) (node (lf 210014103650366) (lf 1044953869933281288) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 152834129715206) (lf 8855193845887406506012) (lf 152834129715206) (lf 152834129715206)) (node (lf 105015642841255) (lf 112162400469050) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029609626) (lf 1130525562327777302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244337) (lf 1044957170481479718) (lf 3244337) (lf 3244337))) (node (node (lf 12953313437) (lf 1080949679992897564) (lf 12953313437) (lf 12953313437)) (node (lf 15235326147) (lf 1008926169741606970) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 1103489672254357546) (lf 131407277777095) (lf 131407277777095)) (lf 3457383))) (node (node (node (lf 1237127) (lf 864785695783780396) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 8043591158634331406380) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 1080990361923141732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 7114014731) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 954862082686664756) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1103486371706159116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 1044916486805815308) (lf 3227913) (lf 3227913))) (node (node (lf 1777813) (lf 7822230220953321111580) (lf 1777813) (lf 1777813)) (node (lf 171531867422760) (lf 1080969475899916352) (lf 171531867422760) (lf 171531867422760)) (node (lf 6510338079) (lf 1130522264061280282) (lf 6510338079) (lf 6510338079)) (node (lf 3309887) (lf 7674728344649111994430) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 9150359772062875484200) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 9150503900445091135552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1117024664621465768) (lf 1103490772168654896) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1116992774421282856) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973254153) (lf 1116998268758081600) (lf 5973254153) (lf 5973254153)) (node (lf 7584210991) (lf 1130517868430622782) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 918833289358835764) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 94565114003500) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 138004682154094) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 119853881704455) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607913) (lf 8486421107193269551156) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568620961942) (lf 1130507970007253012) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 85768618328092) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1117012566570106970) (lf 4094074925) (lf 4094074925)) (node (lf 1013431976714764496) (lf 1130525563267301412) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457357) (lf 1044957172494745668) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 774711497837576199) (lf 1597603) (lf 1597603)) (node (lf 810742502202318980) (lf 8855355982071061905448) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113813212455107) (lf 9150566961834990714964) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192074449) (lf 1130525565414785092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253969) (lf 105565331185728) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 981879283478380588) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 1130500272620437512) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056413) (lf 1044939576281907208) (lf 2056413) (lf 2056413))) (node (node (lf 12147925125) (lf 131948912394247) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1130496975025029142) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7231979450987862016036) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 4362575921) (lf 981890277923356730) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 1035920280117379083) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 1116985074618499112) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 8855473103149164445786) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 1103500669518282826) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 12214952042) (lf 1302663) (lf 1302663)) (node (lf 1062944631225090188) (lf 864791196093382708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 5682263784414951669772) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 774704901707366428) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 12214632506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853205) (lf 1130493676758532122) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 7231979454286396899370) (lf 3424565) (lf 3424565))) (node (node (lf 1286289) (lf 1116978477548781596) (lf 1286289) (lf 1286289)) (node (lf 14161633475) (lf 1080983764853276730) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 1130514568553513002) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 2751602697) (lf 981879286095626284) (lf 2751602697) (lf 2751602697)) (node (lf 128104984289447) (lf 810742498040643628) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465227) (lf 1117024657037197412) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 1103512765085892696) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 954868683447631936) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 98963160514612) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 1130514566540247052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 1044925282898968588) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 810733701947621404) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1008918478931624012) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321423) (lf 1130534358689366042) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 7969885257028256448574) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 7822230227550390878248) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 8855392024062220468288) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355549880488) (lf 1130517867491098672) (lf 136355549880488) (lf 136355549880488)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 756690508365234204) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 92366090747944) (lf 95119098552483) (lf 95119098552483)) (node (lf 1477229061658411016) (lf 9150539935839179931724) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507192058063) (lf 134705745215550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112710479126669) (lf 98962757812231) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 7822284272944942678060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1130484879457419272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 6494001586253917896712) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 1117012563684425818) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080969475564863656) (lf 8265096207105371308084) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769429) (lf 1103496267847827476) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7969849208440028119066) (lf 3277083) (lf 3277083))) (node (node (lf 1279055281468375052) (lf 7527136358968959959068) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592315) (lf 1117015865104990304) (lf 4362592315) (lf 4362592315)) (node (lf 6778806339) (lf 1130534359360454692) (lf 6778806339) (lf 6778806339)) (node (lf 3375445) (lf 1044949476047454278) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409359877) (lf 810740301231980584) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 954855487093506088) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8043708269824413548682) (lf 116555346903124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057856689) (lf 1130514570432561222) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 385035) (lf 116560447463508) (lf 385035) (lf 385035)) (node (lf 11068316686594672508940) (lf 1008900881242652716) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1008921229322190992) (lf 1103490769484300296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 137455329968348) (lf 7969876220142187741192) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117110136348821) (lf 6346436651858344083484) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 1080962874132430900) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 1130507970141470742) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 1044931881713664038) (lf 3195179) (lf 3195179))) (node (node (lf 1826975) (lf 9150539909450900865052) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 105560230330426) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 134705745018918) (lf 65428391780423) (lf 65428391780423)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1116985074618007559) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 1080956277062713384) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 1117015860944076896) (lf 121510062301381) (lf 121510062301381)) (node (lf 13651122103079349665842) (lf 1130534361910591562) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187857) (lf 136351656640523) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1008906384169500724) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1103464381473275916) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 8264916049926136627228) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 136351656640570) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 1103486372645683226) (lf 15101305037) (lf 15101305037)) (node (lf 3309881) (lf 1044942877098541098) (lf 3309881) (lf 3309881))) (node (node (lf 15101075613) (lf 774711498777133096) (lf 15101075613) (lf 15101075613)) (node (lf 5704818755) (lf 1080990361923141690) (lf 5704818755) (lf 5704818755)) (node (lf 9076870068535266394278) (lf 1130522265135022122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 1080958477629521964) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 954863188104085548) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 1117024657037197418) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1103512765488545886) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491191848) (lf 7822284277342989189172) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967054535) (lf 1130522263121756172) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 1044928581433901068) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 864791194482769948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1117004869988712524) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 1103478676735262756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 1044946176975650878) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 810740299017388072) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 981890278997311552) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098570) (lf 1130525564072607792) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 918834390816620584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973270597) (lf 1035933474257403968) (lf 5973270597) (lf 5973270597)) (node (lf 15906480301) (lf 1103489673596534846) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 100067638149131) (lf 1155211) (lf 1155211)) (node (lf 1044931881915957384) (lf 864785690750566444) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 137999850315814) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 7231790284410349322248) (lf 958517) (lf 958517))) (node (node (lf 3422773267) (lf 1035944471588290644) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766697) (lf 864790091615698996) (lf 106114751766697) (lf 106114751766697)) (node (lf 14161600663) (lf 1130534357749841932) (lf 14161600663) (lf 14161600663)) (node (lf 3178773) (lf 1044942875085275148) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 100066027978780) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575931) (lf 116560447225940) (lf 4362575931) (lf 4362575931)) (node (lf 193520556769360) (lf 1103490771363348516) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162443) (lf 7674737355146901635140) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 918820090991050763) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 8265006128515753967656) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979623499) (lf 1035940071327170636) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 1130512371275055172) (lf 16040902862) (lf 16040902862))) (node (node (lf 6346382602072256233604) (lf 98965375500340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 864785693569187884) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 1103472077786349576) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437736) (lf 1044928581165465608) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12147925139) (lf 126453166162020) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 1777877) (lf 138004279754772) (lf 1777877) (lf 1777877)) (node (lf 3522845) (lf 6494001601647080685604) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 864776897476165660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12886466742) (lf 126456051875942) (lf 12886466742) (lf 12886466742)) (node (lf 126459072495778) (lf 1130507971215212582) (lf 126459072495778) (lf 126459072495778)) (node (lf 3359067) (lf 1044953874765119568) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 954855489039663144) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 9150566937645734903848) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1117009263874359380) (lf 1679437) (lf 1679437)) (node (lf 1085498367919390896) (lf 1130525565549002822) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81605370723245044590002182) (lf 123157517262944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 1035922479409578028) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 1044946173351772168) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1252017190627065862) (lf 8264898035527627112476) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 134152566751380) (lf 1116991671688314932) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245001371) (lf 1103496267982045206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 7674737338654227218470) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1008922871206674490) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 855777395541000234) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359079))) (node (node (node (lf 319495) (lf 100067101990956) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 7084360466799689891884) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132676) (lf 1117015860944126048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007219) (lf 134705745363024) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 9328951354) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1116992775226589236) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623812) (lf 1130494775330652172) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3383707) (lf 7674512144379207122956) (lf 3383707) (lf 3383707))) (node (node (lf 1777815) (lf 810733698726395932) (lf 1777815) (lf 1777815)) (node (lf 8120705065) (lf 105565330899008) (lf 8120705065) (lf 8120705065)) (node (lf 8265136760400524181660) (lf 1130514567479771162) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211583) (lf 7674701315354766327856) (lf 3211583) (lf 3211583))) (node (node (lf 1008911880251736208) (lf 8486276985408123666472) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747289283) (lf 8043699256020504772672) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915945) (lf 1130507971886301232) (lf 136904835915945) (lf 136904835915945)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 100066833236008) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 8855473088855513284672) (lf 5973270537) (lf 5973270537)) (node (lf 7584211051) (lf 1103492972131467326) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 918833285130780679) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 1008900880973905964) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040730831) (lf 138001997799494) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 6272586614173472079880) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 8043699249423435006004) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917878626533526) (lf 1130494775867523092) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615114) (lf 918820090991296540) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362575925) (lf 1035947773277290586) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 1130517866685792292) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 7969930296323065118788) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 1080949681536499740) (lf 1597579) (lf 1597579)) (node (lf 774711505958748292) (lf 7822338313941447966760) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291179273090748661770) (lf 9150621000632472748108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713584) (lf 1103500669115629636) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046286980775231620) (lf 12214288391) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538393350187) (lf 8265096202707324796972) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573325) (lf 1103475376321282056) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056411) (lf 7305766411889671651336) (lf 2056411) (lf 2056411))) (node (node (lf 10537312389) (lf 126450951569415) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 1008905279289163828) (lf 12148170899) (lf 12148170899)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 1044928583044513828) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 918820093004709916) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1117024661198012528) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1130512369261789222) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 92368037249064) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 9150593959243499175976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495239061920104516) (lf 119853881786458) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958563) (lf 1130534361642156102) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 126456052113510) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 1116987273641803820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 134705744773128) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 1044957168468213768) (lf 3187075) (lf 3187075))) (node (node (lf 1252017190627065862) (lf 9150341751067296202780) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 100617327796375) (lf 116560447045690) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 134705744887830) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309873) (lf 1071984265803972646) (lf 3309873) (lf 3309873))) (node (node (lf 1581215) (lf 1116978477548732444) (lf 1581215) (lf 1581215)) (node (lf 13624729795) (lf 119853479051322) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1130511270018580522) (lf 131407277777063) (lf 131407277777063)) (lf 3359083))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 8264952087519248678956) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1117019159478976612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 1130525566756962392) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 9329000506) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 1008905279020417076) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 1130507969470382092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 8781316788803793485836) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 8264952078723155656732) (lf 14563844233) (lf 14563844233)) (node (lf 171531867521064) (lf 1116998272918945856) (lf 171531867521064) (lf 171531867521064)) (node (lf 6376087631) (lf 1130525562596212762) (lf 6376087631) (lf 6376087631)) (node (lf 3350935) (lf 1044942878440718398) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 819754099502645288) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 8265096213702441074752) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582760) (lf 1130512369932877872) (lf 131957033582760) (lf 131957033582760)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 864783491727310888) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352457) (lf 9150666030031676768320) (lf 5973352457) (lf 5973352457)) (node (lf 7449960551) (lf 1103500668712976446) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000833945388945089052676) (lf 954862086377865268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1080958476085575724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1103458883646619656) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 6493992579054663139336) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 119855827992666) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 918833287144243252) (lf 132503030800529) (lf 132503030800529)) (node (lf 1108007568218308758) (lf 1103489670777962516) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326231) (lf 7969741122048971030554) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 85769020981276) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 123157516943456) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 134705745002532) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 1071984267817238596) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 774711497837576203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9150503887250951602216) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1008922871475208276) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074417) (lf 134705745264708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 385041) (lf 105565330604043) (lf 385041) (lf 385041)) (node (lf 33538393350181) (lf 8486484153190006341676) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 1103486371437723656) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007277) (lf 8781505937789120135176) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 136348770959466) (lf 14295408773) (lf 14295408773)) (node (lf 3557187621) (lf 9150593965840568942644) (lf 3557187621) (lf 3557187621)) (node (lf 52232909905995) (lf 1103478675795738646) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 1044949473765752868) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 8486457122796149047324) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 1008911876090232890) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 61029808365639) (lf 1103500667102363686) (lf 61029808365639) (lf 61029808365639)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1035920282600914984) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1035920280386322472) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 1080983764853407834) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1130522267282505802) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 131953610252400) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 918834391621926964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794259) (lf 666609718516678668) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 6051198665889813790732) (lf 3252619) (lf 3252619))) (node (node (lf 1302679) (lf 7084324429206577840156) (lf 1302679) (lf 1302679)) (node (lf 1107989974220161190) (lf 126456051843130) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 1130494776270176282) (lf 14832853197) (lf 14832853197)) (node (lf 3178809) (lf 7674701312056231444522) (lf 3178809) (lf 3178809))) (node (node (lf 1581213) (lf 9150666010240467468316) (lf 1581213) (lf 1581213)) (node (lf 15235375299) (lf 7114358842) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 1103496269324222506) (lf 131407143297191) (lf 131407143297191)) (lf 3211631))) (node (node (node (lf 9740061023700435124228) (lf 94567328940076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 9150395803058917769260) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 1080990361923174502) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1130534362850115672) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 105562445217856) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446953) (lf 1080962874132086836) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 1103496267310956556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7231889365801174908940) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 8855247889082935050268) (lf 50029725442067) (lf 50029725442067)) (node (lf 33539064422427) (lf 112162400665676) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321375) (lf 1103473179177041956) (lf 15101321375) (lf 15101321375)) (node (lf 3227975) (lf 1044943977952362558) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 8043591156435308150824) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 1103500667773452336) (lf 61030076801099) (lf 61030076801099)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 774704907143184412) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 1080956277062320168) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 1008918473428697164) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 138004280098878) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552868493) (lf 98962757812235) (lf 112711552868493) (lf 112711552868493)) (node (lf 94569476931722) (lf 8043645201829859950636) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 1103464381204840456) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 7231871349203642138632) (lf 2023607) (lf 2023607))) (node (node (lf 46732801122323) (lf 123154631262304) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961228892078224) (lf 954862083760619572) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901717) (lf 1130517865612050452) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 7969903251635556663322) (lf 3375389) (lf 3375389))) (node (node (lf 10537361557) (lf 7822284264148849655836) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 126456051843172) (lf 4228341791) (lf 4228341791)) (node (lf 6778806307) (lf 1130496976098770982) (lf 6778806307) (lf 6778806307)) (node (lf 3391829) (lf 1044953874094030918) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 100066833522728) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794660253702) (lf 9150539916047970631720) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 927853687049044106) (lf 1117009263874310228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057660081) (lf 1103496271203270726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253959) (lf 116560447496276) (lf 253959) (lf 253959)) (node (lf 11068316684945203691532) (lf 8486511174787770613804) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1080978823360118928) (lf 1130512367248523272) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986864223) (lf 1044942874816839688) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136283269) (lf 6641584557038233780252) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661720085) (lf 1116991671688265780) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558297154224275530) (lf 1103489670912180246) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 7231979452087373643814) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1080969471201902650) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 138004279902246) (lf 65428391780391) (lf 65428391780391)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1116985075625295912) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1116985074618548264) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 1035951066711900256) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 1103500669920936016) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 136351656796280) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 100067638542388) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1130485979237498892) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 1237141) (lf 774704904525938716) (lf 1237141) (lf 1237141)) (node (lf 9076653868811560468630) (lf 918839889314283584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1130507970409906202) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 1044943976610185258) (lf 3359035) (lf 3359035))) (node (node (lf 1581201) (lf 7822194198753371848744) (lf 1581201) (lf 1581201)) (node (lf 5704884293) (lf 1117019159478976570) (lf 5704884293) (lf 5704884293)) (node (lf 9076843046387410583718) (lf 1130525563669954602) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342703))) (node (node (node (lf 106507) (lf 1080958477897957420) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 1008906383632629804) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 137997837049864) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 1130534363252768862) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 112159515033676) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 8043645206227906461748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577716441) (lf 1103503963892465676) (lf 16577716441) (lf 16577716441)) (node (lf 3244303) (lf 7969786150348663422988) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 918834390011314204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455804051498) (lf 981901279213862996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 7969930293024530235454) (lf 3408201) (lf 3408201))) (node (node (lf 12013854883) (lf 8855247895680004816936) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 9150566950839874437184) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098538) (lf 134705745100848) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p41098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c6f242a181160a920e9c2a103a6421484ec3af075a0d446e1806703de0b8411c872d0d9e1d241dc8e0505f6424670280e502ca3352832c45708810a8684283a883a742140e983a8853f03fc0829064841b3f5473641d3875e424473f8d53210a0a7c05f81d30d5e19d433483ad06b601bc12182a11bca42746ba8105042e08341de909f1cba40060469000a13f10ac43d909e841b1c3c36986d10e1a1b3c3798105010601941068039002e07b46ce805b00ae09bc6948d0719aa037c0cb8094842f01940a2420d875e0194386870f0d9e1b4c3ab86d1214208cc1b482171b3a083400b50a1875e0cd41b4421784660da410b8d9ca13f35d421583c1152a393c0bc849712c2076c06d509d80ca1abc33a86610112064c00e80ff021a34a41a38233028a3674386833d0d9e1d5c1b450919aa6019484280bf0d5e19d433090910a7635d40448193054a007401880ff021a3794694814f068e1c3411986cf1b3a1ca40f6909b867a012410c50998e2a07bc84bc239212b1b7439a50918ad21abc33986692121421635786730cd207240e29094853f1abc339866913c2421414f81c9212b070473f8d75212714ec848ce5d211f405c28b429f853e0ea23e8c8150dc7201c3e8429f8dc627a44ee8839054a3794149829e8dc720e44ee86af13c224f40c786e2a10b20e40e29081210a35d2846c735018e1b74381508b838a0ea2840c6af210142160e28839054a379435789e113ba05e449e89e905260a7c1d4470b83b215f214fc835106e1abc4f080bf075e0ee40ee8e0513c641e42b58e6d046b3f5473f40bf817e03040d4870b1aea06ac6a98235211a0eb41d4874906a20ee43678dc31c0a1cb411c908b210a07a46f28839053d08d63858d750356354c0e9815f04aa19d4330908f068e08b6116801f0469423e35786750cc236741a4821314da05ec532470b835202ec05a81d30d5e02240c78193033e06540d0801d006203fc6948d070086025437a86f70da61b5c3a5870b211a09541178d9d04260492846c1a9018202d41d483af07720bec7025085835209541d483af075a030405d80b50d5e0bec3a4874b0d9e1b4c39686f5210a034c15290831bca39fc24684931cda39748458dc306a2354c0d58d75031e067c0d08d291a0e112c0218098a117030405f908983de08e2842c6af210a35d40d581af1aa6421e73f8fd50a0214247368e770816393a842c1a90d5e022484290830afa39fa842c6af03ba063a841c6af036606bc6a98d75210304440c9507f85f641f6063874920f71ffc37d50798d5e03a417d87490d9e1bec063847508ee41ca83bc055014d41d6357848308fe41ce72790171cb941c606a83aca0df1abc339866913c215ac4f1852b0a2141b6037906b83ea092a3f3c62f0dcb1b943f350698d1e1b24833cfb71f5541966ba90638d5e40fe04481928dc705e46ba45c9878e1ad47ee8403092e16520e9c1d30dc6172455ac6750cd20d6a371c15903a5172674181d3156a2b141cd868f0d92204437387f3207e205c37187cb046e0d4483183f70ba2172456150638ce619a4289503f8d1e14647d54ab5956a14cc33486610d51074e0e98ab58d5e2ad455e856b207e39fa0e9c3a703a60eb2830c62701b20ea282fc6b3062a1914325848f0c4d417634f815906620d6280dc5210952406a81fc1c9207e0eb282dc1ff040219f282cc5312051415e34586bca07f0e6c55e8569207e2b14347905110221b9c3f985211f5541560ac835aa0a71a447d5419982f20662828c68f0d95413e7d586810dc21fd23a9c8070ea5413609888058d1a2012825c0fb03cd4126373904790061ac2819d0430b01201619583468b0b1ac42c29033100940fe296903ea08b160c821c7b10dc31b8440286b0a08340d42c1503f8d121a7c354503d8d1e3eaa81dd003006d40e629686a8a06f160481ac79f2067201c3d850318d16133c2938563026613ca817c4c909d140b62ab86bca0571a5c29690298d121aa23d0c7f90f41409e246902581f6036a811c79d0f4f204c3d3502181f20c6a391c7230eab1fe43aa501f8632036a80ec81110261f8280dcfab20331604262c7f70ff21eca25dc4bb019e1312151c08b03ee0a8a28ac3cf0a29405e0468491079e111280ac68d0689404e17f90118e5a1ffc3a4500f88163b12806c77920171f6c389500981a6035c01b50078d0616cc802c6b10f7e1fe4404500383f207ec33e5001892611127ffc6431ffb126c06d4ffb8aba11b2355c6950d553fe623a84ac9fef14d47ea8fe09feb15742384ff3819603540f34ff18c0e1af2356c6890d593fbe2c78fed891a130a7f5c06b01ea09e403e4fe980d609f403e4fe781f20c827f2c127044200da28ac08d092210f2287c5150cda143a2c8c5910d793f8e2c486bc9fc3330c29d8ccc9fbf1444287869b1fb93f3e04683c91f9d3f762458fdb80e20f1c2014fd98916130a7ebc06b01ee01f27eac1bd0b1e3f4e246857c9fa301ac24584029f9f114c244843c9f9b159435e4fcb8a7e1ac43d38fc99026200a7e3c1fd053d3f163fa87bd900e1ef27e1c2bb1f831ac43a287e910153efe33986650c0e3ef62ae86bc9f7719ec336824706b53ee62eb8fac9f6f1fcc7dac81310213ece26984d5006d3ec617986309f5f0e1c1bf4fad83fa094a7d5c6810d49309625184a91849) (ReplayFast.packedGroup 6 0x31a609c7f10e21303e6098617181d43f6037807ca1f71c443f886fea1eb19cc3348516a1cf402c0a250cb84d23342850c0ed214207d402b8087219201bc05983a9075a036c1d7835108e6430486582ab21ba439c12a824d21ea43dc87d8dc51a720b94032810500fa32d40a287110dae1bfc03a80c6a1f70954239806f0ce219a487d85db091601f4878806504d243e287dc25500de174403e90f104d2019423986730cd243e42468516a1f30b7c8688cc70e9f031c31583018e060c0436ec6dd0e9d43de12a8d5b04d201f465250f584aa43ac03e90f1035643ce1348ca4a1e309a465050e78d661abc87390e921d643b47ea84930c8e43c40d58d491a8a18ac2fc8be102f6315a878cd691ace18ac2fc8a5d21df09c46b950eda1da35bc0d98d2aa1db06ac0d78d4ca1cf439c6ad8d39020a43b41388e00a1db01940fa81450e1a1b3c3ab8369066a08c2873d0dd08e607d403786710cd2002407480e521ce32c46ec826f1fd2122c2ed824ca1cf0394873826f04e23342873c0e500de1abc03e8ca521a212247fb8cc30bf2290a004c2df0d5e0bec83f87490012019403486cf1a6a350c39d9017053217e46a250dd8102020c6ac50d181d2039466350cb83ea015c33a866121c60d1c11950a1810e432403780b30d6619d433082d1219606ec1d483ad075e0d441a280ed01b6430486890e321424374876833d0cea19cc08c8d131a12342c16f81ab21cd43b64ec8a75048e185c53950e7810211cc032810520fe03a407290e1010e19cc3388c9d1a3e0134244848b0156402423083d8a1bb355487390dca143428487390e9055a43ae6ad81ab1a7143a66ac81ab1a69439e69781ab1aa9428635982d121c60ebc87290a11aaa437604090dca1cb356c6bf8d391a26041487050e3810e069483b50e180ca0cf41b4814521aa1d5a850c087055a356469a8065020a075c0538039009a428465850dd88e61acc16880870cea19cc6bf8d2f1aaa35ec032810521ba02ac0538447034a046480483bd086a05146c5870f0bf21b4c86fc789085d43760328039009a428465450d58ffe1c32868d0d5009a434286dc2631ab5436613b8e00a1af0194855507b80ee031c83d86e8a1ab1acc04390c905a20ea4869c0ed03ae029a868d0cf1afe09a465450cf84c6099c65a50cb803e1acc04390c905a203b405390cb01b243360eb83a8a197021c03790b58376036a6c2cd85195210246c449e793d2185c4f350a383760eb2059c6b3016642d404390a30306424c16890c983fa0aa20c1d0a31b3a370c12c90a31b3a370c0f5806701660aac0c180b5018206a48498e0507520ebc85c41838306424c702429f860e01f20c1d0a31b3a370c0f590b5010e02cc35982ed05b60b441548031214e35d40408183218e039466a81bb053d060e85a80870552009c0c1847320ea036c0e48e7ea18f0b6c861c067212f425c06350bd8e6208e2851c1bb217921ce439872ca0f31abc83c907f1cda41d411a429f80ce05946a9829f0356428a85ed0b501660b2c70290bd19aa09a485a90c11aea0eb485e8cd500c602cc1658e050592379416c90c30d9e1c3439690891b860d446a9829f218b06ac0a250c3a16a02cc1658e05217a335407282c91bca0b64155874905f60ebc1d450c1834242ba85fc03d00ed42f61d690bd0cea19a40b2835aa17b42d402b806b030642ee137807ca1730bec8088238a16f1ffc39650b5816642ce84990918d66421e16982d7017f022c05f418381661acc06480cd07520c3407682d305ae02fe0fb82a881670a846f280bf212638141588d0701da0a846f290931c0a02fc1588d07010e0ab46ce8057014e06846ba8195017e0a846f290931c0a0ac46838087055a367402b80a7034a34a405582d901061abc08180b30306354c03281ab028a1c4436b86ff018e1b6c83a8e5d210739fc3c6c4750419060e05980bf054237948498e050562341c04382ad1b3a015c05380ab03761abc0c186db1cba14ec84346db8d5e405c22c84571c9e38ec2028e6c830738141588d07034a34a408182d901061abc0c18e5d202e115c7278e6d00d211dc36d8e7f035e05fc06387190e3b200437e46db8d5e124c38541839c0a0ac468381a51a52040c22382d9010e020c35986af212239b432384752166420c73f90b50f1a1b6c38e81830522315c0eb82f317f942d6041842d0782142472750b382fe1c6438e86d30db61bf43c680c7001610b2848c4470d5e3f542308e7f1c7641d40d790b28167424c70286af01d239b47ea8e7f016642446a9509383760ee41d440b38ad202d405981bb0542379404186af0ce619a40a1829f028a1c3c3698719212605fa859c3bf02fe10b438e87db0f19425e84b8702a163013403e50af8d5e02240c750718cea19a4036806f06b641c2856c6cf0dd201da855c1052153031c37f86d70e22051a853c1c120c54296033825f2147051411c87130fb61cca850c0e5213f051403b909d8e1a21ce3ff86e8817f21c405f825510e608b46ce826307723812439c1bb017e095433a86690cc20d141a3805b045e07d46e183ad06b609840b08cd490e306ec1d440bf83760ea405f82a1213a37920e9c2751d0502fe1d782a11bca1abc0e98a8d15720a4c439887510e202fc04186730cd20ee470290791cda42167ea80fb01b6122c28b41d38542)) (q (ReplayFast.packedGroup 6 0x1acc3578ab715262b1c43a82950bf2186432390651b62359c0bd90c701ca05947fb5145a122450400486690ce2178405880b30d6645143238875056233cc67c840d02ca326243acac70c1e21d28a2c6af0ce619a47ea914382ce1432898c08319ce338468091310e95450600481652256374c658840f02ce377289fc6fb0ffe1bca895c08b054a44ac848513d81c20ae417f513b810e013405351398c1e2f6a4e9c6af18aa2f740bc89d2a26f1ad4026804f034d41962449064a26b12042428e3ca2671b5c0bd912c8dbf031c36f8704a2631cc40d7912f8dae44b637f80c6a257021c15282c9050144a63f88776a24307143a783a9075e0c0c3a486cf0df61cb4063823f2241449e63b8bdd05220bfa892c06700d236ba890c17b1aad445e0f482a8a19f0b24119474b83de08ea058c00901661d2c867912102ca02c2689c5c121c902c66d181c5222e37140f7874f1ab6037405882e900ce09543578cb501ce37d47ea82811bfa015c68986d30e5e08ec2da85c11bde3f746f58505082a37e2689c08721421cf43c48d1320ca37c42fc853b053210c41559123888e02aa832c0870d5e419288fd11f0471439e8738732a24300246d180b30e9606ec88b8dc503de34e486780b505d2019c12a90c10472356c88fc733020a439a88ec29117b943961e083f8a19f1d2c04380b3214200246d182e900ce095487281a90382356c04090cea1cb00246d180b30e96445c6e281ef010e439485082e900ce095435786750ce219a41d6907101da0d6c11c80db0e9e1cc46ad86d70dfe031c0d78dfd092e124c2f08def1be217042fc8bdb02f6314a88bc0870cea19a415282c9075a0d6c0b28280a1cb02040418d5b1b8a418c86cc0310551433e06386ff0dae1cc40338239211207a41548dc48e971d2c85150818a1237f255ac1651a711d2e00480b303761d2c6fa8da321220a846e281ef05d2095403382390e621b5c37f86750cd22ad4840835aa1431abc2408485210b37c480b8deea10333ac03f86af1faa37f424380c701be059465a4d13890e12242458df11bde2b362fc83c10a7610ca55ac6af156a1d3c6ad81af15933f546fe474b9b4642441508dc503de0ba412a806704721cc436b86ff19d601fc071847b018e06a455a874f1ab606bc3a58dfc8e9f0224840474b80ce01fc23d82e90e621b5c37f80e3018e06a439786d30f121d2c24984971be237bc2fc844b078210ba3a5c6af0afa16342848df9081637ba004c0b32142424440f9117001206a41d483ad06a2091c3a5910721d51d2e1d781a9016a0b94041825500de1abc3a782b121b20bec3a4874b0d9e1b4c39d86f515923f5407d90ed01b642bc0cf8489032a02540028043053217e468d4ac983521acc32388750c56352473481ab04e209dc6b48d8f215e065486748759592185c566474f835221d466f40098166445c1728083103e09548509091054201bc35781bb07520eb41d78351048e344c0048cdf0e9e0ab4671826f1932444423d848719f23f54680474f99be019417280830d5e19cc33490d90e9e421467c4009875e1abc158800908e611ec24390d901b603ec0f2857d1cc9436643d861710f1344e172808304aa1abc6758d391a263f546fa847b223a436465a4d139a720b9404182551bfa121c88e8cb504de43946bf9063215e067c07f90e11a254476032803b01be41ea872c25504de05ac872400981060ac40708008a237405c7235117903e428484882a101663714674911b01c201fc16f82550376445c1d483ad075e0d4469a800922220ae4658826f1af5446e8509091054206a41d483ad06a2446a40fd0a121220a84059881f1b8a33a416f807f01c206ec1d483ad06a234d488991172232446e88390e8a233019485451178d5e11ec2438dd91faa377a889c0ff020a429c6ac5103818e1bfc36b871121f301940a64a1f9aca405c6b3481fa20602cc172808321424244150806f0d6606ec1d483ad06a2207c66f90f9055a338c889864719f218ac88a8c9904d229741488a1ea22b03cc86d51138d5e3f5468084870366444464c80511fad444603280e504d2443e06386fb0dfe1b3c36b86e90e22443603b8003028943e603283af05ca020c43a874f19f203ec886826921f23262886c83913d2036c2fc848919e943e61318d0519c63fa60288fe88e9f03a423d874e86030c0406348758356441c670481f875e0b94041806f0d661abc15880e1103e43e441c89e913c221d4307857113d635348138646a1f301bc878826301e634bc86dc05100f921d64f488350c3241fa40fc0e105620ebc041806f00ca436c0ba81ab221a09a440f80fb01e643e423d8cc6903f038415882e501061abc87b80db10ea21ac0bc81d7103d43de08281ab00ca11cc85450db81c201bc883910d04d2436c6528d5501e6014487b510d875e1acc41c89e90c1e18644f580090c8e409c87650cf81c20114867809505f6442e37a910990021d2a881c0b3214201bc67581bb07520eb41a891031a72019417280830d5e3f546fa80e308f6441c6ad90eb2155440e69c82e5010637f424391031ab6441e0eb90aea20706cc0328105220a1c4488186d7032e1bfc68980c701be05ac65a51058366085a881c70f0e221b4c36b87190dfe05fc063853b01ba038c6f88df52203023424480daa14306ec85050ffa1f6) (q (ReplayFast.packedGroup 6 0x33cc22b8e40957330343088c0e922b07bc03391308fb31cf488482fe8c270ab467145b9975618445d340b1816200242dbc6750cd206ec1ad83ac816300243ec80b0852b36c42e08e3c81630a540e2874f0166002486e911d0b6e16e43098db10c2e02c2367c8010de916fe83e82fe8163002405886cf016636fc30885be8d9f03a40708db520ca339a2dfc0b300121abc80b8daf090a449405882df04aa1acc48a82ff0e921b3c2df8ab918ae42448328646922b1abc80b8daf055a0ac46bc8ce704fa4194656840d1b69184e0598009038a1d3c14a85b70b72447486e80b104aa184c05985c103de019c05882df04aa38f448a91310c2e02ca48ac0b30b82392c05882df04aa1acc15682b11b1233cc13e90650c8e3904868847b0c56185c03386af18ae2f840bd86d7818e1b4e37f85bd8dae1cc484445b98d5e355c6b385c1202e35922dbd11d038a1d3c86e82950b6a02c400480b30d6a1acc35785f90b6e355c2e08d731aca14246b785b9055a355413e8ca50c2216f43238c570ad6319428285948b7b3f746b18505082a35b22dcc1ef00ce44ca2dbc0b3223a071414a80b100120e6c2dc874f21ba17e43698dbb0a1236bc2de85b7224a36fc64385f909020b7c12a86b3122a453c15783770b7e2a5436782d1044618443a48af5071e0bf248ac6b30d5e452410482ad05a22ae2369c4810b6a0b7c35a86b30d5e19cc33081af0a76184462b8647189e1b4c6d78fdd1b5614141f18c328da71abc48a83c108661e2436986fd018e03948a0c165195916fe37d873b05320a6c0f6817b1af2031c13e80e5195916e6059911d038a1d3c86e829501620e6c2df85c10b724504157914f191e14246494fc98cba1ac47e487eca29f452c365514d8d0241448a5c6b11f922042373c7bb0dce204436551498d661abc3088c570c8a17a462c8c4f0d0216b48288fb50f75451e72085091cc9451667985091a0145060f780670bf244ce16f8255226144ae39e86d30e5e42222dcc295016616e488e81ef00ce17e40e2874f21ba02c416f82550d661abc29d8bd30c220ddc62b86450bd231646278681225644c614c873d0da61cbc11c512b855a449e80285ac901320243584c3389e230ca88ec1c50e9e437414a80b301620b7c12a80090d5e367c6ac80670b82374c80b8509223a37546ef8481035e14ec06386fd0dfe1b4c36b87890e6208e435785c11ba6405c6ea8481002a185c219512381e20bd602b80a6852b07143a780b301620b7c12a80090d5e0a5480b850905ea1f646cf8ddf1ab237542438e298a12377c0d7808500ce38a4063911d81ca437e0b28cb09c53019c625c6ff0dae1cc411f47d982ca44aa17ac1c5052a14243a780b301620b7c12a800905ea184c2fc8ac71aae1f646dd4ac78106019c0f7874b05321cbc497c8010e791f66059800904aa02c414a81c505ea184c2fc84810516020c16f86b30d5e19c433481af0a7624546298ab90bba179c168822318b209f459687d906c641fa3ecc6af1232071403680dd21a21f5e24580da8c27020c0e285090d5e405c3a78d671b6239640d781ef090e431c072856d82ca330a17ac0830a121abc80b874f05be095415582ad0562184c314862b05e60bd42b68d671b6239640d780670e96121c846456d84aa1abc24085f90fb215b403387d7122915b612a84810bf21f6404186af2262021c2b686d70e621d2c6da8d571af203c4245853b00ae130c4978bfc8adb021c35786ff018e06bc2b685711aaa35a46258bfd00ae03c4497c1dd014d1f660418d011b2a36ec732808700ae019c07880ab0e96111c230872f1c6a1b4c1df90de8c2714243a782df04aa184c24085f90c361f6436b8731125e36ec49ac0670e9524be12a86b30d5e24d432285e5125e2b1c62949358d5e24d462b8ac78e961f5e29d8d568c270ac415682ab0106142435790170e9e0b7c67a8d671b62362c72c80670e96015c24381af0e5e1cc436986d70e321bfc3ec80c70c3603a41488e53010e1abc80b874f1ace03c40538509032a39640d7817d0206438c68d4295838a1d3c05980b105be095400486b30ce219a42f09141228a021c14a82ab055a0abc3098ac70c8a191c07890650fae17e471e8d8b00ae09f40558cc308c2102471447d7a26a020c892861b18d61f5c3ec86d30dae1e24398874b1b5e36c41e0842f18ef0f848034613855a0aac041912505be0954357862b22720bd41488c5318ee184c0789065223a031c0bd85711faa35ba88ec0870106449437e86ff0da61b5c3c487310e9636bc6d88d79078210bc02b912298ef020c8928db51c8235a43a5848522661cc2563d11d18ed0a568a291410106002489286690ce217840e2874f016602c416f82550d660a546ab81ef0e961cb439786cf0da61d2439e82990bf2359c83286471ad203a43159126852b1acc8a080830012449433486710bc202cc05882df04aa0a543238ac70c5636d40f7874b0e5e1b4c39e860f05312b1e16f86af18ee31545ee81650c32434489042958d664504145829505a208248a280830012449433486710bc202cc05882df04aa41945638db103de1d2c39786d30e7a0a64307816510e92b1e35785f917b6314c635837702f2401c4e883e1014a30b243acdb119861d2c0729012852b45148a08083001219a433885e1038a1d3c05882550166) (ReplayFast.packedGroup 6 0x387a3afc28d073a19d43348359051a1d7c13d8e1e8ebf1abc5c88c8d070e198433a8669068a3604571833d066e0d8c1c08bad0ebe1aa429888130a322e1c3ce902e851b2a541858307177a0a344f349eb8bba177c476c4990c490a365f083a7075203640e2862501664124308824717b5068633a866903420a3463888ed0e9e1c240e083a906b60c541238be117b618844f548ed85560a8414681a111da23a46ac8bd71aae0b840f7912b05392f5e330867504da35541a28bd715e9412633a866906b62d62638c28d034231c415588ef054a356433a866916b24334136835693cf198433a866916b20d5c1368275068a1a9c57a836317c50a360d0828d18e2279a5ebc21517ad31c63a786750cd20d645ac49e783420a346af8d5b0776200e1d98bbc851b0aac150828d1ab2356c15682b11aaa338402b80b10cea19a440183a7075245840e2835a900723bc869428d91de1abc82441a1855619d4334828d054206843a78709038227841ad83a9048e424c05889e71b8a188415a905f04e235fa1c1c61118e106860d0875f1026200c1c58c830d610a361c18d5f0e9e34f403282ab22ee372c146916f1b4e422439a87af0e2a45ec83181a9029945ee1c18d5f0e9e34f403282ab22ee372c146916f1b4e422439a87af0e2a03fc0a5516f855645dc6e5874f0cea19a41ac917b1bce0ac48b7517b8cc219d41368d81068a2b8c10a8ba0a2f338442408e22a2ef0224152516f836e4304677470983820eb21c1c70907361abc33a8669073a45bc044874f070545d60f482a683430e2c0d0839b0e120e14193916f0e9e022433086af0cea19a41ac8ae322e70d1c8b8c1b7021a064a8b7c2ab05423562384c39b0e120e7486686750cd245bc1dd8b6b21de0d5a8b7c27b1ae5433615586610cea19a46aa82ad056a356c6708345219a45b61ab82751ae54336571833d13b6342a384c39b073a1d3c04486af0cea19a41c1c35916d60ca60db81d7031d06861c5838107060ca4193828d0e1206848688ca501e60aac8498d5b0562338489d81bb219906861558d5f197244cc67780eb034244ea899c2b50562360413c8de68e1344cc6af81b7218233bc06f87088e9f06fc3a74709a282018c15580770dd21bac3ff88010e5a1c248448da722da33bc15a82b11b0209b46f3516d81121abc0d18d15024a06540c78191019a007405341a381121abc0d1514181121abc01d803d19de34540d1c10d03460642899d0d110e20ee41558d5b05620ab46708d5500ae438e04390d2a1a31abc0449049838243340c749eb8c2202ca4f3c1c1218233aa4f0c1c10e9e19d433482ed01620eb41d4835b048e1884860905f04e2184a4edc0ed21c520de824875e906b123c408c6350c490796409881120a1013e15082ed0d5e19d433886690d6602e40f280b300120b7c86889dd13c227a441b883513ce44cc30786190bba17844f689eb202e1a04347864713ca166c0279141222a07043a7835b13b545060bd85bf01ca3fda88acd590bf2359a027c6af13c2277483886b50cc219d433980f31fd201f41a2804f00a6276427b8389064e277c2648fc8a1a30bb40f28009017241c412e826304d235e488a8cac83cb19d433481bb075a43441ad81e504ba09a48a0512184ba36c27f0c25d1aad24f67f08ca48adf09746dd41e5854206ec3348675075a43441ad874f21ba458c1d483af017241c435789dd13c220e441a916d0c4e189406d85b50c5203740ed81e5224224f42be856f02f235ba8b6c473092a123c24d857120fe03a47328e530a7635a22b8c17b0ae235ba868c1bb075a19a4339835121a2189c8b5c49922cf126c28b50d185da175c2e790f510ff1abc3598fd50936192c31240b9a1460a8418282ed016241c433a866906b607141d483af0172126431385cd02ca0a1a05cc74f21ba458c12a912510fe037405c80e101d2459c8b480d3092a123c24d90d11b6a33e46b48e651ca63904844804d01560f0429d8735088e1ebc3c7842ca2d319c433486270c4a17942ef516799d237640439165891e036a8b1c2d905b6367a43fc74f02ca095417d874d0fe21cc489290dd05da0a1c43f823f211216d46588dd30c4218d488ec40d1bb121fe8928d571b5e32b443f86290c4a11cc24d907f035e36ea43fc40d1b6a03ec31a848f10fe036a889c49b0af90c1617680b104aa45841d781bb075a091c1a886210c4e18a482f86350932126c138827721a2458c182874d0fe21b54388911305b24472889c0651bbe444c0d9814ea23b0194313849b09321254041911d21da06cc8538e47199a365472c80ff03da00fc1e08016a2c735246a1840d194145861d3824720c1313e241847f189d457e1328d78a2bb03ac89d515b821a429a83bc0cd01a241da88ec6210c4e18a42398300a0270b6c03381ef218e11cc31386250b6a18a4809874a8e3b031c38e873c8e771ffc39d4613a23a184c67451598d5e375480b8dd28daf019c16f86d6a2af022c15481e9218d45560339089047e17046e951538fe21cc28a8c1451a69452607280e1193144ce338866913ce27a42ee85e30c1e27aa898c25704be32a288ec2b9056235ea376c7f10dd94426033825f217d41f62fc8db0990f1abc2408485189f36c480b8dae986703a40634c0f8c1e0c0a606c8130ebd2eae06c83ac88af1abc04690170882)))) (q (q (ReplayFast.packedGroup 6 0x45a6072909e8f3706a406c86af0f3608fc39a87af0e06031c21486191cb239fc80b91688f3703648db471d8e3a0b9c0d480d900c61e6c3d78735047e46de2da86170c4e39fa3cdc0630e2a429a37cc0950df21cd238ec08105ce06a4066806304aa097c12d8dfd1b2a39ec18d832321e61e6c31b82ab0c82377c6808e7f1cca07bc1bd80df08f61c7414b51b583de0dec1558296a367190419151af837a35ba8d6d189073a423e2b581d116a50c060a181b70d5e19d433486731aae16dc0de835f1b4e36ec180908f23110c060de8dbb189e050c2db8da70cea19a41af81b71aae02040d480d901a2018c35791ad1b86189431491af1b3e0aa41528035055611146d8853b23620c3c6d180e505ba0c028d8c6af16c546be0de8dbb028616dc6d381b71aae1abc334867306f6073c5da908f8a76423c6d851ad837a36ec0a185b70d8a369a8d5c06304b646a601f8076a34f0dec1d051a58dda1d32638c0d103d207bc63851a3882e383427e8e18a34316d4313519f9bca43cc6ce519d8d5e19a43398083010a423c6ea519ba1ca38328ccc2e305b2379a8cbce59202e111472383c9081238d28cac0d908fa12047238e7f2327175c3134d0f8bf239620d1c03b007a339c0d18d0e989f1abc627518fa31e189a8c8c2eb1bc9361606c80d100e61abc6c59017088a0f246c2518f8bae4434725518d875e0c8a886c0d90b9e189a84fc063221a1ebc39a82390022001484f510d80c61bc438a910ca317121c83a51898d5e0e745a851878d8a37928c2c641063d460e155831aa3030b1466f517f8d5e11fc2418d45202e350a8bec9e7177945ee38182970f5e1d0a8b9c6370c4135fe6bf80bf1b8945c68b88d74a1e707dc879517186f637928b7c1f705a545b63b7877c858b021c16282a4a2c318dc312515ba27e031a8a1cdc506f6379a895c08b219143ce04582c3054d27ae338866913d543be066831aa1671bb437b50a7820a0512828c083052d02e60b786a501721d3c33a8669036e430485983588457187433886690d6643ba05cc22b20a21a943a7816f017219d43348359212609a46bf422b8d4a022405c825502de1984357867521e6429c8b9822aa14f1d3c33a8669006207d4853835ea1e70224357801d036e064a877c5db0916190a828c2670171342e35982a905a91d8640387608d4b41446ad86a51a1602e40b590f2a1a303d403e5051a126414285ec40d1ad141460b786750cd20d64352815f1a153ede33a866906ad1be63d786f88f3703bc165831a8d4b05bc05c86a506c20d947db879a85eb021c07782cb05e93ede33a866902e2059c652835904d2200e8498d5a8f37046c35a86610cd219cc27986a9188e305409181d713a91a9608d86750cc20d1c35a867310062d1c35284f31ada147c59146a590062d1c34786af165a320c0b786750cd214643cd815906b20e6c8288fb70d491e6e2b5852b16651b7e36f879a865335343628d52831f450c28b416f82de279c48a86af1722235419481d7039e078c0c78b990ad635bc2be8fd5092e207e6b4840d1ac90ca640f816f11aa1abc4f389150652329240fc8d5103e05bc4f389150d6a198435786750ce6075c0e78171130e063c1a384f31a162b8c0918b86903f1abc40f808922e1207e0b58ca511a602e412a826104ce207c6aa50398c7218920d0c4c50b0505be0d088d30172095433086750cd219cc81c8ae3068a0d1c8ad906b1aae098465283ad02de05840e48510a07302e41b288031759068646a81a116d61abc1948d5e90b306ec84986610cea456c85390c1068e00c400e90910455207e8358d56834302e4330866906ce40e45d640b98172284485e81430cea19a41ac881f036e06841d4481f817228740d08a2b073a21c46af41a1834243446af81bb075a06848688d5f0172424c3348675217a050c1ad881f03761abc521885910b6078c0ef8a4b01b615ac24d8d6ea1a31abc05c885b0651068685e8143017219d4334839b03411fde3fc87f6a17b02e433086750cd242f44fe834721a228440af8358a1a302e485e89fd0cea19841a3811b21a1434e38180c6a1a3057c82f50cd9abe1d3c69e50bd866a02e450e885b0d5e42f469581b72182064c0c78031003a0434684833d1a5e08ac0eb8a2b073a42cc69e50bd81720564508505f9a56456c684479f900e1e7a401c6610cd240e23afc389064e0e020d0c359142102e60d0828d0172200c3af50498932145a817c6b301b6189431380f10bca192a401c8030e9e1abc0db8193218200c415486750cd21acc1698359150531c61548dca97af0d644f3c3af13ce2d6255cc62b17c11d7e05c828d03422ae43af8d569573357c40190c915722a541ce83bb154d2ae635990ef05a124564f38bbc8ebf0a3405c823707761d7a401c6b30116021c169887a8ebf0a346ad80b91abe200c05c8d5f0cea19a41ab89e6860b019c8448239222e356205cc871051a06848688d5b060a355c16d80670172424404380b1075e41c407681bb01b612542478d671ad20214074891505f635643a682a90fe207a485e43058172424404390c906090a360d09093051a1d7c6af839d051a1d7c6af8bd7060e279c18586750cd22ae412383569573188455c8d7497af1d7c33a866922da2a0a4f3c39d16d51d7e3a780890d5e0ca433a866906b21d7c5b5479d84ea) (q (ReplayFast.packedGroup 6 0x463a730c6af1c1a386c80b853b1c2136168ac853b1bbd0ca619491a89a5f17e47084d09820a34d2194c32907ee19a43398d08959b372c1728e2286530ca48ee910d036e0c0489590dd0352018c0a181c523a2372c71182e5018e1bf440087891a5e2b347084d2f8652036406886af088a10241e48e089a1306f428b476b87ee43d2194d1dd221a41d40db8301225643740d480d500c60e6c8c880c70dfa200438c873d235206e40de83290ed636140be91f50022040c08282971a120aac8f989db1a5e0ad466f4d85860244ac0db917106f64782194d0dd1b0a061408283289b0b45c41bd91de8ed706540db8301225643748ee81a900c644348c880c7235206f40dc876b0dfa200439e871920ea05e48fa8e6123ee47e48f791fb055636128fdc0d9019a034435a86af0d66029c056802100b2111423351f985ea47be8f786c51a0d47de047819723de1b146944d85836e0c0489590dd052e0a6c0f68d9d0bf23612730c76b081e10340b68e60a3eb477c6f251f38cea19a4136835920d546a688681b701b2034435791eb22c211128cbc4470881463603181468ed70c04895910d0ed647846f2476ba21a465c8f581b7060244ac86e91dd0352018c8c880c70dfa200439e837b0ed60a5c15591f28ed744348cb91eb06f606dc180912b21ba47740d480632322031c38087db0ed61bec3ff86e907ee41d406680d503d246a489591910ce219a412685db0c8246341d051f3a21a465c8f5837b036e0c0489590dd23ba06a40319191018e1c043ed876b0df61ffc3749075019a47cc8d4c06304aa09b413a91a91b3147ce18d91f1875e0e828f7cd4d1a463404082819702f947b60f981f11f9147ae180912b036e47a605c91e7a22a35d28f2c5f90865478e3628e5ca3c306f48efc6c51bbd46461719190a32f036406886af083e1104229910d232e10243628e3aa32f06f48cb51dda21a121424181bd1cfd443683a80d90c4a18e4180910d23ab10347345075860241d48ea8de723ba00228eac30120ea47548508e0523bb443470051db87323f228ecc2e306f6004c00a818508560a728eac1b7060244ac86e90751b8a0b8c0d48063018e380437f87f10e2206dc83a8d5b060206a4031910d1c0a1b146fe81c7214e34e28e9c6c51bf941d60db8301225643740d480d901a2018c35790750c4e44342da85d723a60b740de91d5018e1bfc3f887771c96439472d83f9077a11128eace4b090639ea8e9d075060244340dd8e1ea0eb06dc180912b21ba00248e491d323aa0c048958009239241d48ed848123b1476e0de8301001244ac8e491d520ea06dc86e81a900c6031c38087db0ed61b148d791a71bbd41d60db8301225643740d4806322e206f473f9075018e1c043ed876b074147560db8301001244ac8e483b323a9465e06c80d10d5e465a8ecc6af090e12140de911aa3af405c72c51d5a25643748e9c1bd1abe386c0dc8d3d020a474a35fc6bf06fa3f228e9c1a9237e446289ad1351c9e11f472e51d19c36071c69e51cf86b2092a8e6c6fb018d472e8328e10a393466416e8dca860306e418051c78f3639ea8e2d0dd1ab207bc8464a1f8d5e11fc2418a1ea15b42b437d51c39c0217346f751c18f3635ca8dfc6af08fe120c70890171c1946ee3cd8e1ea35b46b417482eb1b4d46b66e182e71c4546062048e3aa237446c72c517f8a7637c28b0c3c9213310246b1508f8d8a372a6a8c40d1c190dde1bb837d18e31afc638471d8bf22f4a180c1bd060206dc0d480d100c634ac6998d4d01021c748bf8d511a6a0aa401a81f71a5e096c8478d5305d2426484680e501be460469c509981b203542da85c10806350a847c301036e34ac0de8d4d01a203646a88d35055234cc0fb8d2f04b645fc38e80810352018c31386250b6a458484682e7211d4236846823a9aa30c040de8d4d22fe34cc38e81b71a5602040d480d900c60b8484c8d530c4e18942da8d5104761cd43d78703018e458607280e71a7218e46a44d5184be34e43cd8d50a1330c040de8d4d0d8a423e2db8d3c98e30f0c1e28fc88f3703648b0471d81a207a40f782a91a690c0633a866902860c0438e8c7107360d7c13091ad0f3646ec06f81bd05ce06a4031908f1bfa340416290a72132377a847c10505ce03640688063211e0dec8de823f047216d40f486270552461a8dec1a921cd46ee13082e70352427a3cdc3010e3a31c40a186750cd20e6c1af8261235a0b9c03180e5237646f40de8e7f01020b9c35791bf1bbe0dec5a88b590f36280a8dfc1a901b2034435782a9054a00d4155844520fe120472c51bd80c60b9c13080e5237646b404081b70352034484786c520f245c415582a4a377036431386250b6a18a48dbd1b7047d46b617381b701b203448d783050e5a1ffc3a486c51aea189431491ad1ab6039418151ad81b218940db86371ae5423e357908f16a131c61808261036e46b46af8301028619d43348c70a37317e46e551b7a0220c0a38ec143036e1c748db85b71abd46de180826102861c7418086750cd246b4638c35f18e1447e40387ef8fde1972638cc710352018c88f80d901a21ad435786b305b60b841748de71b96388c15482a5058a189401a8cef0c720c2c2228e1508da38442258a06a35b050c2db471d875e0c040a181b70cea19a41cd835f13ce46b48d781bd0e39) (ReplayFast.packedGroup 6 0x2746357808d055200d42218447088a122415282ab0cd2405c33885e1231606bc04080630d66031c37d87ff0de61e6490a9209058a0294323856b13a2274c2568db50b8239024e8c60f0c2244e40bc89d09c4702cc711512f8d5e42b480b902f231606bc04080631bca367c1748d09225e486e39882e904c245528c3cdeb20ca37d28c0d1811c9d1b6e856902f1a121b6c89591869a13023418080dd01ca037c0738d090552009c06d84891bea0b1467c46dba05e0e6c8d690ad231606bc0408063018e1bec3ff86f30d8a1b6a90ac03b0131482667c840d19e51b6e04680810d5e379415282a9055600d40fb84431b3a111c36d803f0132341a903c0e5241142b6817853b1cba42b46ea82e5231606bc0408063240e031c0728df12126486a903d02f0a7639748568dd505ca06bc18080630dfe1fc4388873123c6481c70850ada05e14ec72e918b035e020490f90ad2429487e07280df1be20b1467a521d84be1b5a90dc6c51c214856031808b21920aa46d88027006a07a40fb82e91b16096c84685b508060a52903c3ad242a481c6d8521580c6098484450ad81a640bc29d8e5d231606bc040806321920aa46d881f705d2362c063825b007e42b2909c08d092a1abc22280292417482c312502fa426123c81786250c6a39ea909d02f1cca484c90a501184be0c0c8089088a42b189c817840d1c8e173473d5213a05e399424c840d1c8d481e1a890a723e537ae07280df19d536ae0318731081236ac6f581ef04be08ea8c7c2af1f91431e2068e14a14b104c713502f8a760c04817848f0c4a18d472d90978d5e481a817d18f06021ad435786b3218e484c84b808d202e11042228035005200841e480db08e2027c077902f045e485420684091c59425e90986270c4a463c863853b035e0204708909723e6041484986b30c9637c42e782d91b6207bc8525219a0e2407a909d18f218e14ec0d780810cd219cc24c8495212e145a863c53b035e02048638625243248149095219860238447298dd50752039c23c808b21920a946d8830f1be2097c8ab50c78102034c23984951c22394c8638dd4a31f14ec18086af231e123c3129203240f023422280292415480e24786250c6a396a8f5c08b0552009c903518f86021ad435786b323d6023424a8441088a00a48c751eba3d60b8c29d81af0102018c72980e708f2031c37f87f10e62486431385b5081a38f48c98db103de09028f5c53b035e0204357920323d6023424a80290889482e357808d24161102903c6b301160a9415480db03ee481a90cce530932103471e51eb8a7606bc0409203240a47ac8ac52039baa022c86482a9065207a40fb9202a42f00a406d52159cc236246f782ad009d484e88e9158a4230b64888520fa12637f284bce5308f2425a906c48f0ce219a441a83ad0c4e0d442ef50978602018c7088e5301ce0eb41a88db105c207bc1309096a41712e406d50c7a192039c1548db103d209848639209a12637c2903c0f105ad481604582a9006a1abc24a8444a407018c71e8e531b62362c24c80e708f20b9c12d86270b6a42328fcc08d01b547ae29d83010d6a1abc3598329011a12542208445231f0f242388d2f81da036a5ebc48f0ce219a404590c90c4a189c31a85de86531034729430181b206dc19480e501be039c1808d5b19c235a4832903923d50c0619480e701be039418080d90d5e06ec0de918f08ae2f5c63891f91a5e386c72c8e7f06f61c72697d1f917ae0ca406f80e701b2463c22b81bb0d5e480c5e992050d8a34ba902c1a9036e0c0489590dd17ae06e40dd91f901b20ca407280e7231e31c4900871b0fe21c446a981052319480e0de81b90cd219cc28881bb01b20c0419480e501ce47e41bd8e152256450c0668593098647fe3208e1ea3f30364180832901ca039c8c78c71037a06ec8e5d12b23f131c631291931bde18e47204bd78652037c07380d9231e115c0de81bb01ca0c047308c7123de47dc8c781bd01b20c0419480e501be039c63891ef225636140dd8e6106f606e433a86690bf2073c5eb8bbc98e318948c98c711c81463e0de81b90ed545fe68390651cd944368fb8e5ca0eb386c70a8cef0a76472a684cddf19d2376429d90651ba931c631c8ceb1bfa41948bf437d9b8a18e46ec4329860206dc06c86af06520df46b29017232647aa1bec32920ea06dc180912b21ba06a406c8063221a06e40dd81bd23a2463c06386fd10021c6439e87892406464c1be817f23fe34221bec6af2406405c8fc920123fa04140c2838d06f60df46468e1b1c2231c48f252019aa6480471152039a86374c7069201820a0dec0c251ff82fe0604082837b1a7947f669e8d4523b24792687c6c51a1d47e68fa8dca8e0b1c14063510d865241d40db8301225643740d480d900c61abc0dc81bb037a39848e88d85231e0dec06386fd10021c6439e910d23c2405c8f791f323f204140be51f9a3da47de3628e58a3db0dec2fc853b0a7a0a6c14e8c930d820e648f651f39a9a14ec6a251ef9cfe14ec83951e19c9e1b1472351dda256374c8c99194a3a3474417182e51c1a464c71151d1a256372c6e99193232146a63f8871123191b563f886d4a32b45642408de4959b4644566518f81b21abc8c7918b1c8e46548eb518f8c4a464c31c8e4708f23902839c6af20e54436194830101b2))) (q (ReplayFast.packedGroup 6 0x5dc1718081035a018c06386ff0fe21ddc37e88010e7a1c6416591d9081a48ba918c58b081e39da917c30100c61abc817857d07f2103c2da86271cda162c73b502f891a126c7364177859640bc0bb522da1660262817c6af09260234222803505521e36249841f205e45620bbc2cb0d5e1e340bb847b090248a67ea8e5282ef1e3417581ad0596020403180c70dfe1fc438881772256109488ecdd30a12429c69a4425a2561094817c3010d5e15f4207840d205d1096895848d223905de3c682eb035a0b2c6898177084a0b2c0d682eb0102018c06386ff0fe21c44914922b80c636bc28490a71a6548a617580632452031a0a6c063029a34e2914c08b06021acc15282a9004e07a40fb82d72452125c69752298dfe1fc439882eb00c637bc913c25f047110961758081035a018c06386ff0fe21cc437d87ff0dd20fdc2128db1052a37c412f823b000a01da212c08100c6031c21292251b4536e66dc858b1b69489604586fb0ffe1ba403182a903ee35e401f826500ed10961e08063018e1bfc3f88777244905de045808100c6031c165830121e60b1415282a90556009c0f481771b12109471e4d89892e338e07c80da884b1bf440086d10df61ffc379808100c63624679803f084905de0408063018e1bf440086d10df61ffc3798ce3007e461c6d88ce7078205da8c3c0630b82096c8464ce38dfa200436886fb0ffe1bcc04080631b16338c1e0803b02ef05dc04a4d1385d602040d68063018e1bfc3f887771baa367c6898dd30a12461a689c0631a2548962e083f88f1b0b2c71a86af1cba1e346f2808b21920e6c8d681ad01024894727850921ae354a912c3010d5e103c2068e771cda488e246858b0af9488637d87ff0dd2379404590c91b8646ac8cf4e35893638d4895921d8c4e173c6f14e358602126c0d6837d23da38d4907850922fe367c6e28d35242f097c84f520fa41238f46e9847517ae3902904c3f708fa11dc6ea8bd71ca547b616e82e71b4538d6180837d093606b40408063018e1bfc3f887770e6238d48cb91a1a34241d28cbc49b035a0204284917f230f435c69a517f8d66189431385cd23d6192a83ac0631b5e374c6f7808b0552097c0f4823a9c6b126c0318e35078246841fc502f9bb2162c6ee4e3587ee37545eb832886fb126c0d680810ce219a417686250c4e18dc2ef80710a1203e406d808b1baa367c1be8d3505ce11d486b44439cfe0b9424280810602018c06386ff0fe21c442218dbb075a0d448538d4c88870b94242808100c607bc84985c11c6a4232165c4430ae20b2a71ac25f1bf915c635790171c8e10242068e351f9e3992165d02f088639fc0408e590ae2037407280df01ce37f46808e652126386c1628ddf0bf20dec83a8e7b04ea190450e831f04ce0b2c6ca507581ca37f406f8d01058a377c0738e65016e39fc6dd81ef053a1cfc3f8873120ea18445f090ab8c8239ea83ac0b700c601d43a546db8bc21b5e2e08bda8ae340bc2218e7f1cb2120404081750602018c36d8e1b1b56377c17285f90ae236ec1d6835121da42ac8f94571a05e110c73f8dab1bbe02040ba90931bfa02c412f86d70ae228726d5c30100c6022c86482a11b760aa41d482ab05d207a40fb83af1b2a096c11c872d0ffe1d2417d920e8db740bc2218e7f0902020403181ad05d6031c37e88010e321cf436d912b1bbe17e41bd91ed053a00440be46dba05e110c73f8481010206b403182eb018e1bf4400873d1b761b6c6ef85f906f607bc14e46db888636ec8178e7f090202040d6806305d6031c36d8dfd04be36ac31590751cc942b62fb8fc8a0eb37f412f808b0602018c15491eb03d2122c84685c11c8d36ae04582eb018e1bfc3f887310b7e274e15582a703d208e236dc08b0dfa200436886fb0ffe1bcc221808100c60b1415282a91a020aac0f4803b084b485404a842502ef05dc00b4443a05e42b436d844313a636ac06f80e720ea424c0044dab8db640bc856844313a6388c172808d231606bc04080630d5e031c37d87ff0de636ac0048de71cc2103470a918720e944be158912e9b5740bc8c58081035e1b6c856844313a6388c1728063018e1bfc3f88711060227449108e15075a0d448538d4893a706bc0408dab13a61b148c582e300c6031c37d87ff0de61abc80b8e4f1c0a103404686af22fe39b48c3c2b1091244be8cb921493a71b144e94dab81be039c362917e888742b42218dab01ca037c07390752126461a6d5c6db205e110c71182e50d5e42b480b918b035e020403180c70dfe1fc490b921d0e620b9404683010d5e15ac20692091f9e12248978441088a00a406d8dab096e185c3088c64a43b388c6d7921d1bdd485e817918b010206bc36d84431c460b9403180c70dfe1fc439886af215a405c18089d1242e48863579017081a487e8498e0ca42f482472049d1811a1abc4e8520985ca018c6da81ef0b820902221d02f215a1b6c0d7808106f61b14221512f8912425a684c3c901de11c2221c44301be039c8bf44439b8607bc17186af202e02348c58063018e1bf4400873d052e274c702918105620f2468384590885274e35790171c9e0234180840d1cda274624480fd242e111236dc6af215a405c18086690ce61b6c4e8912b1b960eb41a8851693a344bc81786db1c4642b468489d1235a0b7c17490931b45) (q (ReplayFast.packedGroup 6 0x394073877d2126492a3a8c2cb14ae1d4484b91b70012189c2e7887ea12f425c165817717c11d463a89251860219d4334905507591d4692a860b0ea205dc3578e0d24a2405c8bc5255a12e1d441658a5702ee388c5f091b7243e36d46fa82db2345487e3578fd4a36f0b2c0bb877d212f1d4435782cb0602295c2be8177236e4954711847b212e00246f382df243d425e8499096a4ab0c043348673232638341d6835124a714ac28951b78ea20b2c0bb91b71c4611ec92890930162296428485b694b3127c35986470ce219a46d78def0bc2097c3158a58a4a346b490fc751059605dc0408063241b38342848d3d020a06ac85451b7893e1d4452b81770d6638b48db86250c4e192c2e691c305b636ba8dbc17714ae38b424f8751212e468e18080630d660ea43128627075e18a432585b50b9a470c6d7825f236d425e3a882cb02ee468a716c6250c6e424c70f475185961abc1808a570afa05dc90f840d0ea238b4004840f24a538b61fb86af05960c042be81770cd21acc33986250c4e173c325858b0a26483470f4751881a487c52b81770596020403186af0ea2388c2428a5d03e61ddc3f886ff018e05ec7ea866907ee19c42f086b31b6a191c2e08a1c8efb1abc9284751881a487c1fb86af05960c0452b857d0efa1d4423e84090652023422283c90c4a425c716477d8ce219a431286270bbe18d46da82db1be91d46206921f07ee0b2c357830114ae15f40bb80630ce219a420792530752189431383af0c5216d42ef863524aa36d46fa83f904be1df4181876f0ea149561de83c12272394a929ce150b163862928cfd51c29493689586af0afa19a43398dd91b96162c1d683510a25487e0bb82cb081a2f863578fd517c1297635783010afa29741de83c1065244e63579071811a11126dcd07101b5297624286af060215f403183f9081e17046dc4a5782ee0b2c33886690d66123424b849b1c46295c70688eb227237bc3238009016218ac6d785e104be296652c861714b944e60bb82cb092e487c52bc1770596126c7118497091a19c433486b3081a385489c8df50c8e00240588db50bc2170412f8a570c1e296289cc177059612342068be1a12638525eeca1d0c222f8250ed13917b907ce16f82e91b4505de16583010d5e05dc06e80e501be039c925924906f6493404381f311d6493c22b8fd5143948d62fc8b58943b23ac1cd85690cea19a47208e53228e01c41af923516b217e473648eb891a125c72041f3859605dc06f80e7249a021c072924b24920dec06e83010d5e28742be924f03e6110422c88eaa49f01bc06d4a1d8596124c50e524d8d5e3f5467c41f387ee1abc7348fd51ca639b42fc81f2a4971abc7ea8df4a4931abc7ea924599f20b146ec52379bca0b146834e698ce219a491b4a1d82ee039c06f80e50596123424d902f1ca637d467c82c51bb20dec2fc81f301ca039c6fa8075143a1b6e13a8e6883e31c6439e878903e107ce1fb86710cd21b6c6da417783e605dc92252478d66127c23d923920e5491604686af0596124c22283c9202e389c209924482ef05dc16581f308ee108291cd2390c49108604686af092611141e48301084215f2921c58b1c63103c2048e3082ef1abc165830103e6124c2be808d088a0f242208447202e05dc17181ad0102018c06386fb0ffe1bcc4758e27008248a46f7841308ae0ac404c5229811a1abc22283c90052110435989d101b603bc7fa4bc5882e3912475c40d0843103c2048e310b1638b20f9c17706f606b4165808100c61abc0f98473190a108471e80710a12351408281470e261f6c3a088eb2326397423d922891d7351423982e307360c0433a86691b620d7c0f7829d1166427c30c825f1cba48d46f84421859605dc0f98c850d5e0c04239857d06f6120423a842108522f1447588ef248e490c73684b701b5490e63882ed2485491e357830108e615f41cd86750cd2491c284835f13ce078c5de52478d5e49167ea8e40a4871acc3128627096a39042e6864aa46b19c433486250c4e362491a4c858d5e0c04239857d08fa0ca20f9c17705c606b4165808100c6031c37e86ff10021fc438c873d0f121c440f98c8503e238f42849241a14e3512642c1f302ee0b8c04081ad00c6031c37f87f10e220b2c640923b1c96321486b8e3d0a123512725d1930c4e173c725523b80c6429c91d4ff9a326189431b8e4a990b1abc1658301190215f42bf817705c602040d68063018e1bfc3f887110dfa200439e86fb0ffe1e641bd8569245607bc14e842721ae48ec642923d0c3e18a47fc923f9faa451c6a4523d80c616d4846825f238548ee72785091aa5435e0d6808121ad32166408063018e1bec3ff879907360c0433a8669190a48cc72780710a1236241af88b2a467189431c8e578c6e39a2642c6af060232042be857f1ff218a420b86251cee13f47274c81892e126c72741f382ee0b8c04081ad00c6031c37e88010f121cf438c82cb06021abc91981f103e615f4194c40f081a395c2c58e5283e705dc1718081035a018c06386fd10021c6439e8789246607c4165848d065107c61bd82e3035a020429e91d90bf210bc14e88ef0536111c00881ed03e607c415586c102fa06541cc80931f9232046428057015d48e631385cf0c9548ce9198e5d24060ca291bc6250c4e48d631b85dea467) (ReplayFast.packedGroup 6 0x48a4646837b17a623942fc8d891c793236031911c8e3b1abc7238ddf1cfe405c1bd871d1cb10dde04080631c5a083420691d1018e1bf44008789225605dc3578ff9237232346e58e231c1a405c1bb8e109ff338b47fc820c8ae305dc0408e7f1bbe15c48db8e58a37338b4106912b00de05dc0ba83010d5e03e406d88e50d8a45c247dc44b11f538b68498e2ca36f0f048f244438886377a716c40d1c5a06b462584971c1938b6206820d225638b456681770102018c35780c70dfa20043c491b7191a372c7068e23202e125c7088e1b06ef17e492b837717a546de106912b1c5a2b340408063018e103424f81770d5e1acc8db86c523720dec5e985f90c1e185c5ea8bd10c86174472384931c7946e66ef84971ba5445e89584251bbd391636292209c5b083489581770102018c357849b092a1264625840d1c1a323c6e98e471c7a36ae1bd82e317a6031c2fd86c30dfa200438c873d030206140088109020e476c14b4c4b835a06bc70d420da12608322ddcdab1bbd0f0e62580c686fb0b84844420d8786083470a80fd02ee0c04357837d2072388c2dd8e0d00e2405c5fdce1101b6244e357808b237224622ddce231b4e1abc338866907ee17042f089111226036a1bec3c3041a38546d381770d5e19c4334848b091e38342f08e230b82314c30791ff18a908361e1817706021abc33a86690b7611cc5fd837d1c5a389c284835f041a18645c8420d8d5e0832713c6af08e60c042be91351c823f3c2c58e27082a3912716c6af08e60c042be83f7090a44d47368d139f9e490a5fdc6af17f6462c73f84850902475c8f04bfb88e61abc7348625202e18e4732847f1ca516ee2dd83c317f606b40408063060205dc1be91ad018e1bfc3f887770e22344c52e86af0ad2435c91f4d138d5e0c042be8e6d246248ea5fdc1770d5e19c433480d3091a125c24d8493205e23ac6da8e530bc217046298bd10bf20e743078d1317f6315418782a48b770f0c716923324aa06b40408063078638b491991ad018e05dc35785bb07ee405c88b925b06f6343c5e9525b80e20c0492cc6c51cca377c07e9096a22f06b40408063018e1bf440087890e7a1c640bb86af1cda488483980fd06f607bc8ec842d11ca060414b84470126065415580ad1a0d16ee8d6817706021abc33886690bc247842dd85c11222314c5e8837b0d8a183c6ef8d9918a916ee37e88010e7a1c640d6817701021abc73f8c9524420dec0f78181030a0a5c5e886c30212041c1cc85bb1f9138b61e18e2d235a445c8f0848b241b39943628e6ca22f19c433483f70bc249540d6808100c6031c37f87f10e62034c0bb86af241a17045e8837b0d8a377c88b8240a41b06b40408063018e1bf4400873d0e3205dc3578e7f192a39b4910848923c60dec0f78bd30302061414b8e578bf61b0c084810723b538b60d683c30102018c24a848f0932394c6da8e4107820b9c06386ff0fe21ddc1fc83c58b6a395c31043c3878a0f0c239847708f611d4716907287870f141e1808100c6496471691ad081a483292cc4971aa148063ba8bc590021e221e2c3c302ee0c041e2847308ee11ec23a837d20e50f160d683c302ee020418080630d5e0f141be91ad018e1bf437f88010fe21c6439e87890e2210345e2923b00e2405c28490d723fa344c07c90978116036a5e2c40d21ae350c2808bc49c330234220437d8d5e39a403890171b120df452bc37b11c90f161e18497093646b41e2840d1b5d0f1604081ad00c6031c37e88010f121cf437d87ff0de6124c24b80d302ee10346408e3d14ae10c421685f9000e425a1e1c1770102018c357840d078639bc1e28e1b1c1a06bc80b8e11240246b471180c70dfa1bfc40087f10f121c4492b8013082e386428281471a79480631291f78c6e387a737c6af08f211d488d43c5878610341e291ad23c249543579017010206b403180c70dfa20043c48177082e496473791f7035a02040bb86fd10021c6490081671ced49660388081035a018c06386ff0fe21cc41de8015236b100c2da82409cdf1bf4400878902ee02048da9220878b0c043578e690c4a189c03890170c6e16d46cc83c51b7e06b40bb80810602018c35782e7018e1bf440087891cb6378c216844b06f6341447280ef01b50f161e28dbe9b33022c15286bf8622036a1e2c015035a020403182e7018e423437e825b1002396c6cc87190e7a47648798de2878710340bb808100c61abc06984731cde386c6468e0d035e405c24c8e11235a388c06386fb0dfa1ffc40086f30e321e2492b800700260f0c1e2818502fe0e3492c86bf1b95496616282a519de0aac2258098a4af47942168dcb08960b1467751f7a3ca47da8dac6c51cb2377c21682c508963402737c40d00c605dc8da8473010206b48d680c7236e478420b847321ae1b146a685051cdd46de37e88010e7a1c640d6808120e648848ec91b6a4ab36ec3628dc2a36f1bf440087890e3206b423980cf01a605dc0409073244210b41bd84470892112c0c08e3b1a0e065402c80a8a36b06b423980d30102125424c8e3d1b5e0b9c06386fb0dfa1ffc40086f30e321cf43c48a57085a001c8ec90979ba60b141528cf30556026252bc2e7019e034c04084470892112c7138cf3058a01646e991b501551d466cf82c519cd0b2e67782c51b9505de16581770ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x379c0d6808100c60ca470282eb018e1bfc3f887770dfa20043c481071bea0c0435785af225624642078571244637e22d7ce051bea392c2468a5c865308340838df5091e189431a8e00820f08340bb86af0cea19a424f810708e6031423b847b08ea39bc8399247234616bc80b85091c220ca471a45af88ee11d423986af1c7a023422283c921490ca61af818386f62d420a6c6af2109041e24f820d02ee1abc35981070c8e0534004818301622914206820d020e05340048183016229640f9849f0d66191c040817500c6368c19480c7035e4204875432980c61bf437f88010fe21e2439883291b8a022c1548d7f03d2096c11c43298d5e405c6f88177010217e421884a318ad053624f820d0d66041c323840d02ee020403186af029a0ca48958acd191e06b406386ff0fe21c442d7862b0d8a2f5438e837b191916be083832922562b34040806302ee103424f820d0d66191c0a68c8f035a031c37e88010f121cf438c81750d5e16ba194c14d093e083435981070c8e10340bb83291c5a06b40d58bcf189538b608391ad029a127c10686b30c8e10340bb808100c638b47118da7191e18ac7e7825f011616d42df908d055645d2716c107235a020403180c70dfe1fc438886fb0ffe1d240a6849f041a1acc323840d02ee1abc716862b0d8a2f541ce830304be48ac6dd4e2d820e46b40bb840d093e08343598647029a0ca420b8dcf9cee141486b8d52991f1abc7118e0d1b9618ac80b8e2c8fdf1b146dd46d38102018c06386ff0fe21cc491345afa0e637948b891d917aa128c21643298ce219a472785e11f9d05361068107081a02040318de71bde38140d682eb018e1bfc3f887110213474c284814c820f103424f820d010205d41808107075a0424194912b1c8a0d4424d849921da350c9088dd28653083408483010652468c8b182db22fe36ba194c08100c6126c24c8daf1c8e097c16d81af22ae031c3698dd282130c046f7849922fe464c8d183291b89041e206849f041a05dc04080630d5e1fbc2d7912b1c8a472424d84950932312c6478e3d1c8e38346e980c706f61bf45e988010bf61b0c38c873d030a00440848107231e0a5a2d7c40d0b5e06b40d58c4b1c1a2f3e2848d3c8b5f10343f79075041a020418085af1c1a369c8bf82db1b9607bc91e86268b5f127c20687ef0c1608340bb808100c61abc35982dd018e1bf440087190e7a445c3258dcf06f62f4c0c2841300220a5c156916717a2168434985c30f8e204c3dd85af179d459e2e6923d1b5d373e106849f0d66445c325808100c610343f782dd018e1bfc3f8873120ea44746e980710b9a104c20183c71b9d4476180917f2341445e20687ef0c4a41d6106808100c6034c24d8499189636bc70682e704be031c37f87f10e6241d42da86210c5216fc15582a52112374a83acdaf00c61d2c83a47ef8c1608340bb80810602018c3578de71bde322c0d69017093245fc6f891931b8a450c6d191ed03de2f4c91e80c70bf62f4437e86931002170c38c87c9030a201c08481070fdd3fe63078c529f9f18ac5fd4e4b9bce474c7024e458d6648e2716ce110bf2315a638c60f17a92fee3578c570c2e3152522c62b04d2291248ccde70d8a38120f9d1ad03e6060a1bbc0d305520a940f482ab21710ca61708da2841b05dc18086af05da0834037912b065211cc1bb8bfb23ba31c48c58e2d1c4612045f080fd01b6186448c4e2da31605dc18086af0e3a0dec71388e51b112fee1bb847307ee11f42418be113a240e489a4be18d5e399472992290af90dde23986af08ee11ec23a8e6f20e615f48c992291c790ca61bb8329035a424c5f08c4a8653424c1948377041a44ac03782ed02ee0204180806311d631c48e880c70dfe1fc43888bfb1ff238b47224bfb9c2a388c07e89d117f538b63578e2c9c8b423c6f248eb91d610946488dab0d8a1c726d5ce1509163832648c4251cda122c72744439bb2122c6e94425891e1264720432986ee0834895808106020fdc194839b075a0d442129233016636ac0828e45088649341729118884b0ca41068301075a0d441bb912b02ee0204031842501663914221848d0926376472982e5192139161fb86690ce615a428b4dab8652083418083ad06a20ddc89581770102018c6a48d3513a20b946a28c91818e46dc5e286fc884b0fdc334867322cd0ca61bb820d225605dc040830100c61abc6489233159a031c37e86ff10021fc43c487771b5639142b8857d2452109419483c1236e48ba722c08100c608348958377192248cc56680c700de05dc18086af1c8a38b61bd88e50d8a036c07e8e6c99230ddc106912b0102018c6488c95159a031c37e88010f120ddc64a820d225605dc04091170ae21234249902f236e394a64ac49b091e3992648c377041a44ac0bb80810602018c6488acd018e1bf44008789192a36ae6e58e151c4627448db8e10992b020403180c70dfa200439e871906ee05dc3578e4506f62f4c204818503021b143618e3b002204240838c951cda3f3c14b91e3073217ec7e44c9181021abc24a848f1ca638546488dab1bb10dde1bb81ad0356424c6258d3d0a1235421bbd0931c5a0834037817701020c0403186af081a474406386ff0fe21c441bb8e4b1ff2388c70d8e0d202e36244898e109ff344ac037817706021abc38e857d2476) (q (ReplayFast.packedGroup 6 0x41c6fa80ad0d5e1c0c0a6847f15911c768c491b08e0702b4083820d08fa120c6f884211bf907ce05686af03e6462c21285bb090a12047ea86d38d5e446a2ddc6af04691096056918b020e1abc7368e65090a120471390171ca50ca68508e0483e702b41068301035e372c0f99159083e11fc71a8dde83e7120c904878d1bbd06be239920522fe483a084cdf523d63712056c20d02ee042405683290166002405881f3035e09a41bbc06300e61abc33886691432290c30b82910bf2183c5208875202e17820d7c20d015a0ca400481f3016202cc084810702ee02040ba830100c61abc338866902fe06bc8f58d9f04be290c30b8a410bc20fdc8ac8e2921d20f0a0d7c107021202b40bf820d065200240f980b30102018c2468377018e06bc2dd4377860202b41d483af020e04240bf848b041a0ca400481f301661bfc3f88425244a018c12f8376884b486c6cf4329815a04240838177060201cc35783ad06520b6421286d3091e20d4313870300de091c865884b20491c0e056810706020eb4084832905b2109436988351b7d1b4e0408db506a2352422bc10503564462212c10906520b6418080ad07520ebc083808100c6097c84487350e5a1ebc3ff87030e92031c18181af0c5232543124329860202b40848107041a05fc247883523d6378a0bfc30107520ebc0318dd90116432415082a91b6a0aac0f4825f05b642e2056c109020e08340bb808100c61abc40883292256472406386fd10021c6439e8789084a1b4c52e84571c2a388c70690171c22244c2fc91e50862004c00a844702fe0a640ca82ab056233bc07880ac88af23ac8e4881101021abc1bd8bd311ca06140c087ef0022040c0828195052e0aac15882ad08ae29148fe86c50bf21c742848e3c94bb1b4c2128107102202040318109041a0ca489591c9018e1bf440087890df61ffc37981770d5e297470a8e23236e38440469065091244bc6774a5d8da6109408388110102018c084820d065244ac8e480c70dfe1fc43bb86fd10021cf438c81770d5e0dec5e988e5030a060400980110206065414b82ab05620ab43f78a450c2e0fe2522cd291a0e367402d8a448fdf1abc5e986b30c8e31c473646d3884a041c408808100c6042410683292256472406386fb0ffe1d240bb8de51b96472435783bb076609a46078bfc884b041c408808100c6042410683292256472406386fd10021cf438c84250da6385424786270b9e387a369c06f020e08340bb808106021abc1bd88e5030a06040088103032a0a5c15582b1055a1b4c247862701b6173c0788d048da7347c67c8d8f1c8a016c06780a6884b44ac6ec848f24390ca60838811021205dc04080630d5e10948d680c70df61bf437f87ff10021fc437487190e7a1e2439883290da61fbc70a8e0d1b4e388c80b825f1c221d2c8f285b5077e29667ee8e088fdf05dc083828b11d646b440880810d5e0dec5e9818500220a5c15884570fde41f46e147ef820e2044040817706f60614001806304be01da369c329020e083418086d31c2a36ac8f58dca8da70ca408388110102018c21291ad018e1bfc3f887110da6370c91587ee8da70ca408388110102018c21291ad018e1bec3ff8749021208340bb825f0da60f0c2da8a590d5e185c3088bd3073a0c0a52cce4f1fba38ec20a8dce8da71acc3238e6d078616d43088bfa8653041c408808100c610948d680c70dfe1fc439886fd10021cf438c8109041a05dc1fb86d3065229641bd8da71c46097c2e0874a94b319a433885e102ee02043578bd311ca06140c08bd10022040c0ca8617052e34a48c082ab056201746838a4581e2029a2b8c2a7055616fa194c107084a20440408063235a031c0848329244a367a194c177041a041c21286d31022020403191ad018e1bfc3f8873102120c0412f832923d60fdc8aa8de4865305dc1068107084a1b4c408808100c646b406386fd10021e2408480d3091a15c419482a88ae3379484785708da719a433883f70bc21abc3598db50c8e39b42e08ff918a910960838811041a02043698425148a466452e8a591b4e07bc91e861f156f18d470f4a598102018c06386fd10021cf438c810902ee1abc1bd88e5030a06040088195052e0aac15882ad14b2246603180c70dfe1fc4398891894bb041c408808100c608345229199018e1bfc3f88731021224646da4a45820e20443698425041a0c045228e0d22fe372a522c10710221b4c2128109041a05dc04080630cea19a416e80c70df61bfc3ff87f10e921cc488e8d9f04be2914314830306ae4622522c107084a1892408c1ad0efa312a369c6d3102208348cc810902ee020403186af018e1bf440087190e7a29146d3837b11ca06140c08011032a0a5c15582b1055a296667391231af1291637f87f10e62018c48cc25f21112046106810702ee1abc33a86691c2a0dec1ab83bb23122ed2369c3f70da6123c5eb88111bc51b4e08481071b6a376470a82e701160aa40d6832983d21b4a084c107041a05dc18086af1bea04241948e05001202c46d185af1bde053424591eb1b8a17e41308a428b5f00246d180b11c0a1abc33886690d660fdc2e085e118a62f44520825b1afe0a2c2fc82911be22adc83282d28213083404080631bce06b41948e0505d6031c37f87f10e2216bc6f78de71c0a06b408445af841a) (ReplayFast.packedGroup 6 0xfe46aa877b03d6096c3d787350475110e083810906020ddc0f9c6af03e5108603a91e8821301d405c83010d5e0424210912b0b5e324422185f90fde38f42458e528b5f035c083912b0f1a1d3c35780d30602064c01882350cea19c433483f70b5d1e3603a80b9060235a46ba89d12229108603a81090c3202b4069810701720c0435791ad084232443c6874f032600c407f82a9088617e43ce87efa02e2744720479d8e5a05fc2458e3c8f1b35a42458d648c33034c03a80b906021abc246902f092635a472981930bf200c41548dd88843041c084830108422744906442180ea02b408391ad01a602e418086af0c321d3c0c9803101fe0aa439680df23ea10842fc90c119e9186623980d300ea02e46ba8d571ace445404290f3058a0aa46aa8ce103d2037c8c3410988e6035c069810700ea0c0403186af01ce103408480ad0f3a44ac8c886190e9e064c01880ff046a1e348958075093e02e424e85d123ea3a0c2fc86d38d8a1b4a3cec075081a04240568107235a1e72084c0d701a601d405c83011902362424981090bf238f23cec0e708e6034c18080630d5e18643a78193006203fc154872d0f1b107c80b91591a861d2e04190a88e5b11cc03a80b900c61b6c04180c70dfe1fc438887030bf205146a2470380c605146a946db88e6034c03180c5010a031c87d91508c33039c23980d300ea02e403186af1aca35d480b91151ace43cc16282a5010a355467082ab018e00fc225913f013116be2ed8275239d10960d88d531a8a108e2fc8d348843430468343c59bca17046cf437780ea35d4194c6c51add0b2e35a86af0d660224043808d19c211b447d8d66846b19d4334835904a5074e1738d9e820f05dc03a83010d5e041c6af8e150112064c0128ce309323542083c17702fe01d418086af020e074c6b481f38112064c0128ce283a705dc0bf810700ea0c0420681f32326359404481d283e705dc0bf81070c4a18dc03a81f3011235ca0f9c17702fe041c73480710602338a0bfc0750602037c0738cf9218235a2083c075093602b424c847301a6041c171808302ee0c0403186af018e1bfc3f8871103e610346b4874f032605fc6a441f380ea0c0403186af1aca1d3c0c98d4302ff03fc0a3410782ee01d41808107225637646ac808902fe074e07c924e82ff01d46ac8089093210340844177891e40e2061c07506021abc6af8dcb0112030a083c301020e39a4313862500e217346cc8de2820f05fc03a80d3092a126c24c81070212031405682e702ed05fe06f80e7248905de042847300c6031c37f87f10eee10341e290e4821301d418086af1aca030c6e9410780ea0c043578d570186367a062c07506021abc6b38dd5018743640c940ad836206d46a6874f1add01d618086af02ee02b406e80e501ce030c0628deb1bea021c8329207020e02cc05885af1bde122c8f58dc50bf201d45214107891e36e2062d093018702b407380e5020e07cc0bf830102ee02b407280df01ce041c08486af018627440e98e231c2217e4062879d1485074e1808177015a039406f80e7020e042406189d102fe0374357837b17a62394927848d1a1e05dc08380c30d5e03140e98a18818705fc1808177015a039406f80e7020e042406e86af018633bc711808720ca38442fc89170fae08366d38e230d5e19c433485e11c1a170462940c382ee05fc1bd80c282ff02b407280e7020e05fc0f9d24b1c9505fe05680df01ce041c92482cb239602b406f875101ce49240839237060205dc0bf81f323c201c492c41f38d5e19c433483f70b821784488925882ff0c040bb80ad01ca037c073810702121abc3388669091617848f085c118a6183c36290ab17f504263578df51c2a39b4922837b0d8a2f4c73285f91ca6124c5f041078602041c2479039015a039c07281091bce0dec0bb86af01ba37ac04388e301b5041e05680e701be03940bb86af1bea3854922837b0186031436d8a18818b01d405640c38d5e19d4334835716a102b60bb8301041a02b423980c503e6030c059800901620ca42128485190e47ac8ca825f06ed030e0f980ad08e6041c1068177060201cc35783a9075a189c31283af0c5205fc061883524261084037824701f63f5406d82352196212a210c0c5243e08d42108c4f1b7510860319010846b37c423f8dfc8187083408380ad03e605fc23986250c4e030c0bb80810d5e1acc6fa8e450c9636d42f2825f202628641488a4282ff11cc1808109035e05fc9098dd508fe487c6ef41f3815a05dc35781f30842462c212842306f62f4c30c8234884702b4210918b020e1abc8bc8e231c36405c2428e26884307cc056847306021cb4210806f2326484c2118e0d08fa3842211c4730c4a0c0490981770d5e0dec9018bd311ca108c06d84b917851086396870303e602b406180c500c610843c691bf1b4e386c706825f0a1234f4082918d0e1a1c4c3ff87db0dd21ccc03b874b008216d452c478d82ee08343c4cfb707761c72210c72d0e0607cc056847306021abc23e84830842386c7088d130af91086056848308fa041c106817706f61e242108c848f130a2c35786b31cb241941698d0105622a32396c1f3015a11cc083820d02ee1abc33a86691c2a39141bd872d1c82405c729847f228e0d7c5a8472d815a041c23e84831ca610847324703841a))) (q (ReplayFast.packedGroup 6 0x43c485f414d818602f418083ad06a244ac03a8d6708424374695814d1ab64444239847d232635920a6c07500c605dc6b48475220502f606186750cd202f4084874f06b61c22084c0e5018601d440140bd81860c0433a866902120eb405e874f06b502f605e80751ace355c16d82e105d2356c6ac8d7521e60b1415081771aaa33841558d69007e46ac225922c821304240a3c74f0b6e030a084c10700ea356c6b38d57021211fc23a8d6f243e35a2084c25f00ea359c0428063018e455c37f85bd1ab1041e84980c380ea0c0403186af020e04246af90cd01121d3c0c98443006200cc07f814d1c22405c2228e0d08e61254244849301860aa45668e1b010606cc0a380c6829b01d408490cd1abe1abc0448301032603fc0838443017202140a68da72256372c22085f91c4608d417f81b31c360dde24d8fd51c890bfe03182ff018d08d6239847d232638320a6c08500ea04248668d5f0d5e02241808193021a34548578195020e110c8a08de722121bac40086f5029a06cc70d877d218233bc2258096829b041c0848de700ea43346af86af01120c040c9810d1a2a110c88486e90ffe1c3407f918c8213041c03a83010d5e042480b814d225611041e1839f0d5e405c046841f00ea0c0411a90731aca064c019844509261b4a11ac6af011a0c04031823506ee064c221803301fe111423984890926051c8ce80c6828f018c37f87f10e2210340a38d48846b01d43a78234878701bc24a920b1c8905363578109202e01d40a6839f815a124c89c85af07921d3c2808e311ac9053608391ed0d5e042480b841f00ea0e7c0a68d651b5e03943a7878c873f04240d186af011a0c041cf8193006611142068489092648321cfc1a306ef01d411ac23522c244e211ac49306ed068e357901700ea0c0424a913900660f248318d6308123592084c075017204240d1912b08421d3c2128109034644ac21086af01120c040c980ff020e110c3a79191046a018c1cf8d451baa020c17f80c708e6491c8c58e531faa39621cfc109034644ac21086af01120c040c980ff020e110c3a7919100c602141cf80c708fe1204841439f80ea02e4895874a85ff46a437f41a3846a0424083807506021abc8d683c30e9e42bc0d181b1015a350c24b870a8347041c0848235235a0f0c221874f03461b6c0a641a3821246b40838235078602243a784430d5e0c040c9803101fe0e7c2b881a308fe120423a85bb1cd9068e8bb82ab010a1abc0448301032603fc857819508861d3c03180c70df61bfc3ff87f10de61ba438887030e020bfc0d1809519ce01dc164915e85ff021403180c70dfe1fc439886fb0ffe1d2415580750172097c17f860d047d1c0603181451a7115c635780890602064c07f8033004a1d3c380879c878701d46ba84211ab6359c6b28d57010a12041e181b1015a142469543c384be039404580750172018c06386ff0fe21cc41e182390c1a07a42b842358212041c03a80b9046a44ac210874f088610948c884210d5e0224180819301fe1d3c1fb913500ea02e4031872d010a031c3a5c6ff0fe21c448c684238846354a396c0631baa1d2c6a246199be237142fc8e04846b0fdc084810700ea46b411a874f0e5a02b42d7840d0c311cb60838109235a08d435780890602064c07f80310cd21d3c22183f70ce60e7c0f98109020e46b411a874f0ed50e7e154872c846b0fdc33486710bc244d403a86af0d6635d46b38d570b8208d40568fd50c8e0e7c50e42358b82021403a8d5b04be03940bfc063078504260838075060204240bf823500de39148c98d650112409211ac107021205fc11a80890e9e0c0422186af032600943f74811810a44623f7d1ed06021acc313862501b603ec32585cd238636bc2d7878da42e350a11ad1ed00ea356c6b38d651aae039412f82350a1234ac0d8909e846b01d41808d6522fe35640428d5b01ca02b46b78a1f123105fe084823502fd1b6e6d892171a8916be03a83010d5e19a433981f30159110e18090c11bd508d635783010e9e0fdc33486730ed607ce929857c82ff042403a817f0c4e173c6b9417f87ee01d433886690c4e18942ef86352179042608380750602018c35780d308e6123c24d849902fe02b4084874f032600c407f82a9088207cc71e8d43010a42a20f9c0d30d5e0c04084819300621d3c24780d703e608d42e791d4888346648e48dc483e7034c3578301020e04240c980310552043407f874f00ea126c056848f02fe11cc03191ed0db6020c06386fb0ffe1ba4206817f1b6a347c8848df4821301d42478499103d041e03a80b906021abc08381091abe388c0448193006607cc2fc8e11202e11147068489218d07ce0618109820e0c0435a86af0d660424221912b03e61e34210849f011a11042228d09249d110e084807506021abc22185af011a405c2228d650066064a2d7c443020e042418081f30b5d1e760318d531bca370c72781b103de1c0c38987db0e6646d2380c6af01120c040c980ff0e9e01d405c8063010a12042fc8d35028a1c4c3ed8701018e037c8608ce88b5f01d41808d651aea1084038808b065336241944443821201d418086af0886023422280330792418c84c444382121abc18084430afa0fdc08391ad0cd219cc2d7874f24a516be1fb913500ea018c6ba8d571ace10842e083c121e6) (q (ReplayFast.packedGroup 6 0xbfc23686c5091a35ba084c66900ea19c42f0814d1aea359c6af809101160aa401382c50d6a19d43598109052a0d5c2368300829b024404582a900e6053465c81d3851e387a0a6c08100ea024404582a9004e007c15282ab058a43cc14586750cd206b40a683f71b120834165816506be074c14783750da639721bac6b30c861ad4236837505fe185c2dc428f81ea009c00f828e83a703d4338866903a50dd63578e6d246e47bc0a742cb80e6051c661420d81fa1f5a0a3c07319aa12046568067028d05360d6808100ea46b4048808b0552009c16286750cd244d40a6835f05960a541068d451ca633d407190d6841b1acc35a82c508da022c15282ab055219a433885e1224a07a4145820d06030b1414582ff06ea1d441808db485ff1abc17f8b8e86eb17047208cf30603112c30b8b7a85ff2e9c2138b78841b02046a98e6d246e467c727810504190b2e04081ad029a43d214fc37906ea1b047e4414d80ea44d4892809101160aa401382a505560b148798109052a05940a6429581fa123406d410980ea04240f9c07319aa03163628ccc80eb024403986690ce6031424d849900ea07cc65240758122031424c849b00e619a43398075197207ce0848516818b022c15480271b32189203ac081018a05dc048808b054a0aac16290f30516449403a920f029a04240f98db11a8a394c67a82e7020a0a4e071911883e701d4334867506be39a4067912501020b140bb808b055207a4013801f054a0aac87981f3020a0a4c29d829f0e390a4e7328e471b2a3404106c3c1008a112c0718099002e1b5437b41f38d661ad423686af23e6352466f814f88962dca0a6c0731986051e0398cad198e32a464c82e7008a112c071915b013102463388669012203140c281ad0356312c7088da71b96388c69e85090bf21784706820d0b8205ec5ed40c5828e357c0d880ad018a34aa0a3c1ad0356312c69e80c58a1201d2048c0c321ba01cc33a8669018a0d7c0a38185029a07cc0488cb91c22369c7118d3d01ea17e4082806700e632e403886af16b22e440bc8987226e053c38987db0e66422412a807c812319d4334835f01860dec0488db11a8a397403381ef020a2d6430b81a3a1ce0902048c6750cd20d7c061837b034603d41bd86af115e22cc5a88b590852108c2fc842b020a370c0f790d7029e1c4c38887db0fe21b643a0871b002e0a5c0be803901220aac0ca80a71a0d07ce0a681470cea19a4062835f0ce217840f98e111b4e383471185c10bf22e9a0f9c669028e19c42f0814d030a19d4062835f06f607cc72e829516ad07ce0a68147030a19d433480c506be43d40f9848d052507ce35786690ce607ca149c37b03461abc5a880cf01ae1ad43598b590bf2109c5a6846d1d060134147c27f00f9068e039923519a905360a381850cea19a4062835f01861abc6e58dd51a6a3794240814d23be435c7ea86af092e13f42be8073196203d403586b50ce219a43598dd901c633a402681a308ce17240e9c07d04fe17720d1c04d010e03d40ec80a8829b379464486af0ce219a46e985e1078a2d5c5c78ba706f20dd429e86c12159051e33a8669018a0d7c03986b50d6605dc0d186a51ace32946b4806b01ea051c24c80db010e053416541a38cea19a4062835f0346051c03883f70932189c2e6828f1b12074c70f428f82ee19d4334835f0d6a1abc359818301ea036c043846d03a638447308e1511f633ba0e9c37b1165060e33a866906be01cc3578cb9127a060a0d1c1770cea19a41af80730d6a1abc3598cb11baa01ac07a81470932036c04388d51186053623684271175051e334867300ea145a062c0c5028e05340c2d1e70d4905360b2814c830319042f7414d80e61abc3388669195a32e46618cd506f617e45e9893d0a12178436b8cbe828f0314036807301f2051c73480db0a12059465280730d5e24f452b8cb8828f01cc0a381651949051e24d8073029a051c0b28ccc829b01cc2b641478932449423980c5018643740a388010dfa031c0b2853b093605dc03986b50d5e32e4663837b09562f340b38594828f126c0b2873d0e3214ec0398cad197231fc0f7837b053a02e40c28e57030104263348673020f05a428640c580e6437a061c0c305c60b846d340c383a6372a05cc297002207bc0c28db10a7636ea059c9eb0c4101ce061909300e602cc0618301017101ce06180b3060244ac062810721824244039804f13c2216430940738166030c083800906020314044806f215e0ea41d681db01b6126c1a880731a7206cc6fe40c5818602cc18083ad06a244ac03986af21da10848498376817b126c72240b3a4a2030a03ac49b1cd101ce061830100e602cc03a810701730f0c00440b38172030a03ac14700e602f43579017018601d403186710cd2355c6b28d5b04be0b6c0d180b30162178424285c1238a21548ab40bd8d5e405c0618075060219d433483ad13a20d6c3a7881e80e7030c03980b98212424c2214073818602f418083ad06a20ea48958073220e030c18083a900ea02e42108d5905b20a4c1478d5b018a189490c830f10d50316334867322d501ce06180bd06020ea403780630d5e053404490af032603fc08381db01b611cc03980c701060214062407380c61bec37f87ff0fe21ba4388814501860c041d6835100ea018c039905f1a72) (ReplayFast.packedGroup 6 0x21403a8d6f00e632946ad8d5f0cea19a433980b907760d5c3c483b30ad62d942c9814782ca144205ccd6f1abe02b46ab806723da356c6b480b90dfe1fc439883bb0207355c6af86750cd20d5c7f083b311720c12048c07500e61abc3598081012232e47088da71bce019c16d8103028e3f543be86470292060c19441499c46369c3388669035634f428485e11c1a3f3c2e0817b1439051e0398cb901e6198435786750cd2386c29d8e1f06ae3fa40b58d81068a345419e8ada8207369c6f382db00ce01cc65c80810292097408181ab03a5040e357849b037a15f42bf877d01d211d40398cb901e60ca437d86ff0ffe1fc43cc8777020616fc25681d90556112c0a3414980e632e4079806b1bce369c6258e1b077606bc247828f1b96022c5eb82a90c4e173400f81f702910a3e33a866906ae14ec23f8da701021abc0f7828f156e2e4a147c48f1b4e097416d80670d5e18a430f85b5211a0be45b141d382ca34f20d7ce1b189601cc65c82db00ce020470a80b903071bfc3f8871102ca429c69e4147a27633ba081c475093618a430f8e1f0b6a17348cd4091810201d403986af035a47b404881471faa040c6618db11be23974729806708f603a406386ff0fe21c440b292408207024403a86b30d5e051c7ea86470cea19a41dd810303060d5c1d98b6d0c1e24520c1c3bb0d661abc7ea86470cea19a464583570306279c1ce81ae829b0e740a64103a3da06b40408e051b8639b4033847501d2031c37e86ff10021fc438c873d0e62040c04583b304ba274c83c410380e6335407981ad010237948b881ef052e0aac1588d072276276c0ca81031a5107360398cb1198e0dec2fc8ab8829f125c2f04147812244340e6809100ea19d43348147058a053c64983570766060a062c0730189073603a83ba835f183c5ad41838e3a14f40c18914834718648a1917c830717dc14f8b4a828f053c73f409180ea47b40d680810d660244145808b054a0aa4155802703ee0b5c0768147035e036c0d1848f093236c46f88d8b1ca6449412b8182828f01d4048808b055207dc0f491ed0cd219cc06c81b9037a189c2da8147059606e40398cad22623284033823b020a46f20d1c6b300ea024404582a5055207dc16b80ed004e0aac14591ed035a02040d780db0936126489282c50f1214ec64a856f030703a41d9907e82930a0c03e41478b6a07a48f681ad1b4634e403381050345042639a87af0e2a0522048c1ad0122036431385b5021236c46ea81b9039a3512084c09101b2189431386690ce606e40de8109028e0b2c0c14147819a03540398cb1051e378a084c075028e074c1808108851f01340bec5e500f9024603a86750cd202446f8828f1ba902e60748479018d024603a86af01223f5417f830103a60dd43c4830106f603ec3578fd523da06b429d80b910021d9c1d981ad234d02e604087190e7a05f405c43758d5e3f5403a8073127a1e220e9c37b00ea47b40d680810d5e1acc16981d3056203845468869152a14ec2148dbb018e07bc8bd43018d5e3f5416242ff8d5e3f540a342c5829e37f2048c0750cea19a40488d9f1b460a3e1bd8357077607ce1d98b4a812301d404886af03e6126c2be858d058a0a3c17f8300865311d4619430181e6076489d42ff83de0dec03391ed035a020433086750cd20aac14b873f0e7a0d5c35487f110021cc43b391a721120d9c5ae428fa3da37146ec8ddd01d20a3a162c49b0d5e15f42c6856923da1ad435982d308da0b141bd82ff1bea33e41588a95151a109c54442ff88ea0bfc6758cfd01d2435c66f840b22890bfe23a837b01c6112c86b8a8905622ad2162d1ed1b8a33a46ec8ddd01c20a3e23a91970816374a0f9c06723da06b4084814706f607bc0a78e6508ea03cc0408dfd01d2031c37e88010e321cf414b817d855644ec4ed81951a46040e081817c828f053c6ef41098d6a1abc35982d308da04241bd81d3028e37d473282b10a762a320e9cd01029f14ec3c441478d5e112c5448bc3056214ec6fe41098d5e19d43348ce91bbe376429d844b06ae2dca048d1ed035a02040398cad198e32c465a806701d211d41bd81ef018e1bf440087190e7a0a5c15582b1055a3264654808700ae276c0768c9d014e040c0ca817c80eb01d40488d5f238235d436291ae812301d40688073012232e40848dcb03a60aa2084c091028e388c03a8e1102120fdc33a86690bf206e41af81bd0d5e39845c84147812246ec03a409180ea053c0488e5d0d8a06f472c409180ea06f433a866901220d7c0a7810907ee01d40d480d10ce20bfc14590f3058a0a9415482ab006a051c0f9828f0bba3f420a3c3f7010219c43348147051e17741ba42ffa3ea0dec3578b5916a217e48f7414f80ea1e6c0a78e5a839b0414173806703de068a0a7c07501b2189406886750cd202441af814f054a0c3c38e81bd0a76471a0a7c075037a19d4334809106be05dc08483f700ea01cc339814f039a1c7449e82cb82e214420e6c0d90c4a05dc0e6830f23f5053e35a86b308da053c1bd814c829f1abc6ec8ce91b0a053a0a6c6af16b22d442138b4c821301d40de90f5012306e403ac09101160aa40138075029a357c6ba83290122022c154802700e6053465280f501b601d46ba8d571ace357c16286b50cea19c433486b30bc235942e0810906be)))) (q (q (ReplayFast.packedGroup 6 0xa9a165c68b09e50a96357854a853f1abc2a6429b8d5e153a14bc6af0a910a4e03884028153021c05440a7810e029a147c68b09f10a3634584f4846b1a2c278422b8d1613da0f9c68d068d07c6346834a83a71a24353418d811206320c5c089031506460448190839b1abc2a8407d883e01f20d7c0f71fd1068e0378fac80e701cc661419f80e632d20c9c073196106160398c9882ef1fa43a2416f81ca44220a2c035046504962c984c28207097c8b440c38afa135c2a740bd8f5e1db2048c2e700ce06b48d38091211102b60d5909e81231cc43f8876880fb424c02140758ede1e42021c0730cea19a4359807502ea1d3c03e83bb06b205bc0218cc31c2237c403583b3169602448958dd50522031c16982d1009a03ac85d40918cea19a403a874f06b201f41dd80431a8a37c470883b3036201cc66180890d5e36c489080c3036e42bc0c9819f01fe346c8708d8b04fa396a021c07502ea19d4334874f06b205bc03e80890d5e02140db90c1215e064c0ca819f0062009405690cd1bce33bc68a806501c2010c05e912b1b9617e41588e23012a024411a86f704a638343f885b50eee439205ec075036e43040568cef215e067c68a804302ea4334032807d1bce01cc65c86af0112064c0188195010a369c12e80bd0206372c8bb8d0b04fa387a081c2db01c2422415886f8817b02b403e8de704ba01d40ba807319721abc04481b70326007486086750cd21d3c1ac816f017a282c2138a06818f29ec1ce8a78815b01d40ba86750cd21d3c1ac816f00fa0eec05686af036e430435a86b30ce604942368fd50595030e12e8a04817b1ad43598fd708d902b604281b7215e067c0ca90c10e9e01cc3578cb51942452464c8c9d05ba01940d88043015a025437a88010dfa0ca40638cc708fe3f5466640ad80e60aac1589177196101f603a817500fa02f412a828d04e602b205ec07d00de01d43a780890d5e19d433481b7032600c48e740ad80fa44ac0398cc319620a3c2fc8cd480fb01d43a7808900e6198435786750cd20d7c0db90c1215e064c0cf80310552030c03e80ad197233bc68a8dcb04f244cc1a38d811a160512056c0890d5e06dc0c98031055203fc857819f01f243040ba816f0e9e1ad433086b30ce6040c0bb80ad017a3f540b884f302fa11bc092910c82fb00cc00e83f082ef06dc8834145867a298a03ec075036e42bc07c81750e9e19d4334835f02de01f47088dcb0bf2075c71191f7064501f63578089036e064c00e8025215e03e4860817502de01f408140bd817a1ad4359846d024a375472e8d451ca633d404181b1028a11ec07190fe815b1abc044819301fe00940ba816f0e9e1ad4359817701b611b4239849b015a04946ea8d451ca633d404182928207075c38e80730d6a1acc6618cb1084e17e40818cd502ee11b20a6c10121c10526035807c824b1c742138103829a2d7a062c0511fd502f603280671a6501d603986610d5e19d433486b300ea44ac05e86a51906357c6b38ca51ab206142fd80c51ab6049413b826f10fe1a9c1dd8d5505a20d146b783b3055a040c53386c30a6e2a1c19383891f9104966ad8073194a357c03786750cd20eec0b283b306b2092c50281f504c63552062c0bd00ea44ac0c281d31ae502f603a80bd035e0312081ca6d15760d8c54f40c5817a01d40628de72256372c7088073197219d433486b302ca0d640818e230bf204946c082d1055a098c4f4412580e632e4079806f21b5040e6f3912b1b9601bc359824b04a207d42e78d8105a221fc156826320de386a062c07319720a7c139806f01e61acc895817d21620b5205ec0750cea19a4081812506f6031405e8277077638040b2835903e50316092837b020601d489586750cd202f4062816506b205240f981a2829301bc33a866906b21c7412885cf10fe05240f98df0829314ec73d40c582060eea05ec12506f6040c03a912b00e61abc65a80c5077602f41d98bb4817b01cc49e8ff7017903160398cb519861abc3598cd5018a3f5432381cc824b01d48958073196205240398075225632c40818dc50cc219d433483bb076605941ac817102d61aa41a38b6f140a0d9456a410380ea01bc152912b159a06b4092810304e60a7c359817d05aa0134868417d84e603e403786750cd20c7c18d817d003e0a5c125410386f606b489590dd00de01cc35786710cd21acc6618cd5090203142fc81bd1faa2f4c47781f11b12200465f86fd0ece0f04081822b04ea190c2ed8bdc845701cc6638cd50bf2120407c91f106360aac14d87430f5e1e3c252842e824b01d489580730cc21abc33a866919620a7c6bd81651a6a05ac0328105214e0d141ac8d110e1a012419e87ff15a62b6c3838179024905f613980f900de19d4334816506b2073c1258251005a05f4115924e854b01d414782f9009a0a9217cc27303a603e4895806f0cea19a4359829f05aa0c7c152801f0036092c126835904560b160dc80da854b09cc07c90fc853f09cc03786750cd241ac14bc16506b10a3e0398cd103a7173c8b941af80e632e413b8e1e830707d4117414984ee378a081d135018e01a447485f91c9d02e60398cd0812312648c9407580ea02446b380b91ab61abc7ea8d6900e632946ab8067010a357c8f683bb02060ca40d881651a55040e37f87f10e62040a05cc0911ace) (q (ReplayFast.packedGroup 6 0x154250fc22305a9246645980d11176208c48c838d0d020324046837909ea057c0f981e7064a1c841c081791185287606880c903cd0e860b383a091130c9419381f311110e864e983a111852866043808b06f63bec0cb8f0a874303440af878d117622cc04483a1074a208c45f88b902f20e7428f8f1c8743078c1d7815f0f1a22ec4598087011205944118179117e24f47848ef11d22048c09080df14320da403b83a10de12866016808904aa09841258f1693d70e2c82749e9898611b24f3c02b00361a34345814093c315ac2a049d3811a02244e8c4d7053522ee4598167122e274445d80d103ae0e9245dc1d71175274604380890d76057c0d348bb811a010c81889190d1a1af40ec85650ab202340458089117e231c45d88c311aa14742138f611ef60dec78f493d917e1474463491991720d8c444491782ce1eb446f47718ee220223d7c7af09cd24560fe824c922709b40c1491194760f8451748fb82b2133c11a85110a26125c7ed46d38c2e1b8440a88ae840b0a4436942038406081433e48ef83ea09c4126443388fa0f041fc9201086523ae07e84c091d312041e085c107f12396042847f0a6d238e09a81f0915f1a4c364487f81f242d243ac0f910d306f406d485990b23aac1308f3c90b309741348ea483cb07943f9485587c6401a40fc06d103d212e2cd8570906f18bc41ac6e50ff5207e038850e8e7703ec0768ee6802b175c129400b890217e417280e30896025c379873b09f210bc218800b002a1d2c0bd829c812b42cc04a481b81ce46aa409c05f006d203e2d1869d0cf920361868607013e0b4a405c0cf049a201e00f8148900718ac18147cf89221f3a3d5c4a510361eac21e860f0bfa1944363480193220e4c5d947ff8b3215423fcc5990c2215442e284030f751fc640a85990f7a15423f7c4ab10351fb609881f28eb7158c3ad47e9827207ca3efc55b0d791f762ad82348fb7135c15247d9821a062a3eac60f0d911f4e26882348f9f0f3c14947cd8d0a0dd23e5c54b0fa51f1e34287af09d90fd602e83ee87d70fac01083f48f830bcc3dfc4a90f730dd437286308f6f11641e483ec8f5f11141bb47ad8d2e40a23d4c56b0b051e962aa84d105951e763fa903c8f371e7c3de856d0cae139a3ccc1590f2f1a7c28b479586561e1a3c9c69f06b11e46267828c8f1b133c165478986560c123c3c69f0f0b05641ac47838d1a1af23c0c4e9088a1ff47d5477d8f6216023bbc69f02b2149c288477389921ea43b8c7a109d11dbe27883788edb1fd47d5476b84461c023b4c421208d1d9e28e84e707b611c424f85868ecb134414b475d827a0c123adc13305951d4609e81f08e9f0c1c1dd474b810a120429b4747810e34ba3a2c55705351d0e02c80a88e83386483883c91fe91bee07d86fa8e7f06f4813473d80ca16bc80682168e6b1a341184731809a02a20dfc57909ae0a5a088c1bf0222062a396c60708dd1cae06786248e4f09ec8c24725822e062a384c0f500a61c22390c4d70aa615cc14b471d845a08bc19681f28c3f0ab40f6861e8e37158482b471987a60f4433e47138aba119a388c3cd07d91c3624582928e17133c11a470984fe0522383c05307dd1c0e24c82928e030cac80a46ff81fa46ca37ec2e103de020c86142c580da0b1231fc63f0d791bee2c781e68df3158435e46f58c0a0b5236dc1c91ff91b6601e80768daf01440a446d5879a0fc2369c83706fd197632e834a8da30c9c1bf444d889a025a361c56105951b0624584bc8d6718ec35e46b1878e0fb2355c03507dd1aa634486bc8d4f400c119467189323f6a330c4f706f11976399839f06d1187e16c87d9053118668028570822700c408981f30465184e86a81048bf703ac0a445f7878e0fc21e6c3cd079619f22e4c6ed00ed16fe8a586c68b7b425437880768b7703ec25e435d889e110c1bb435586aa19bc1ae4145804205122dcc067211916ce09a8fe48b630b9c86b45af88fe4392106c071041916b603f92148b570b84563457f882e403a03bc06300ed15c634185b08473019c11c409980fe026214cc0830531025603f8094885f021421743f980d20fe211ec0670479090603382408477019c11d423f80ce08fa0a5c065029510b6042842c88630214218409780fe025a1a0c687068113b634284ec89d71a1427544e98d0a13a214ec083053910ce042843289cf1a14273456f8d0616ca2b6c6830b55154634185ac8a9f1fe43e5454d8ff21e022a5c7f90f7d152640387928a7b201c39045378ffe473227cc7ff0f0d13de3b9877089eb1dcc3b244f38ee61d1a278c7730e4d12ae3dc87b6894b1ee43d644458f721e92221c7b90f2d11063dc8784887f1ee4392443d8fd21f52215c7e90f9910a63f48794884b1fa43c144238fd21f021afc81306bd108640987ce8807204c3e343c58ede1f7a1e1c7af0fb90e863d7875c873f1f6c3ad40179002005a1bec8010e550de640786b086ef2034358437590161ac21afc7ed0cb9005e3688016835b0dec0d682e307410d2e033837c820b041403290c486931a5c82c43478d121aaa1a2c0f71fb10ca607d8fee8637023421e40af810e02ba055c08701550c163468348860301bc7dc424b80de092a17fc08d087d094e0378252849f01bc127424d80de0932128c06f04a10aa604582a885f3022c7e342a78116) (ReplayFast.packedGroup 6 0x26326b9caf1071a25c26b7c6e10f3935a61c9838712cd33561b389fc87872bd41c68974822712041e140ad84c202b2085c10b02252fee35b8bfa998f1a4c66a4bdd85ba2f72661c261213d200e074880291f7149c47d473d83661cf2081c2db0205329624f8ca483330e340cc4099808a026203fc06700fd1eae6618cc6889b183c3d540e381c61132393c0fd0e4d16be0d8821680d301a42d74d1f80be347a685c4751a15341e0e18d0699c324646704c8f8aca323a37dc1c9075517ee0de86fa8b5b037c2d645b780da00a435780d720e201bc2db8042809b01342fd4d678bca0a4a6b2ce1905fe13441e4822a9ac700d41534d5f842a0afa6adc2130aa135662cc8ac694b3179c52c4d5787c215ba6aac59b158d354e3f1862e9aa300c400e82309a9b0fc464983ee849f07d412740b78cf2177a05ac261020200f405b8217018202d42dec5bd047d02de01e82610e2a402c84a86ef047e02dc03b4d498cf60d6a6a2c26d20d9350e0f58259047134f624d8d39839215f25e6c1ef179934d602d8140900320041c3838d133d34ce1cb839914ed337e456892d1066240c09183e51a2d32e62ad82ca994b103466f457f994a3b2c2bf8ecc994b32e46524d2f86ce28ca695c69f0a120d6a616c3e1185934a67838ebf012b00ec04a4d23957218ba398c1eb05ce08e2075c0eb0e61347e13d82c31a3707dc1174d1583861f62689c5a5006d344634790670d8d343e28e904e9a170efc224842c9a131734381409581be025403b4d078926151c2be4d05807a039403b4d018d36176a67ec1c5075533e60fa825299eb01640534cf38ac208aa677c4c909cd33ae3d8858699d3131c28b4cb183d632c2673d0430b0d20ee332865f0a2d2076423881d024620ea670c06d00e2143c06b80d50f4a15f266fcf8b08263e7236fc1b1192901fe03f82db01c21c1204cc2b9013112b636f84ac99ab18442e14cd18cf619bc28b4ccd81ca097c16d910e998f3e2c20a8f9e998710242078f92997f38fc2098e249973103c2068fa6926b0b8449a48fb8d3e23ea65acec5080e3afa009c01307f132c612b85b8995b00a400c8ca98d160fc2652cf9d082e3e7a650c6770cd6144a64ec68d1f99326631e85f4992b0b9c84f4c938ac21e32648c68f0d8d323e30380a508e132361e0842c991708542b74c898b3215b2643c5570f0532160388c85081a104c7874c8580e201ac74484051d0d320e014801907e1320634b81d298ff05cc0988ff298af035c06a807100da315c2be4c7180e201b4267851298af135c28941098212090262ac6af01ae032c25e902d18a7035c06584c30c0612f2627c69903a5312e2ac86bc98670c3c1174c0f80de01b4195835a97fb01bc5fe826904ce3c9a5fec06f00d63a741318e948efb2aec3be4bfb8e6a0b525f0c01f04952f761d9825d060516e616d85b897b707ac174823a97af40241494bd58ba223ba3c7d05b04950f0e217861b07861e3a5e9c0650366434a5e8c1b1179f040410b4bcd85c209025e1c557086e06fa5c9c68d1fe12e3e124835696e701bc126802d01b52d6e1f18b518b3615b2566c1590d3e2b2626b82970f9e145a563c3e10ad91f460dd90968f5715ac3d586570ca617f43e886c68f5715ac3d5853e9577146c55bc3e30f35234632b84e30ae122ce3f1863088a30e6404983750852114229fc56b0a7d210e30380a505a5208e1dd82ed0c5d17be25288230bde1a5c41145ef927a17bc0e94823894a24f42f688df108623444598ab71046233255cc54b0fc9208e55c838d10452ae63408259200a1ffa55bc02d049622cc068808b01123ce478c837b075a3d0255ac08701160c1c11182ce894b12944594a9f87321b82546c8ad024620ca52ec4a30c59296634a81d2917312842c044a5894a22e2463c53320511eb629487ac894b12940f188c68337024c0cd49178aba245a52bcfb50d9129161f2856c9477111427344a5894a208a4f5c56508d9230e18a864a9047075c41144a590ce022c04489eb117e236446181790a42149c2528f1a93d7219c28e8a3b088a27ac32984e707c623324f5c51d13d528ee1c5868106ed28661f184e6922f180c48b493d810e022c18787629233156c291878c922f023404384b508d923fe26484e891b30234044855511b123ae32984e891b3134414d48bb807601da45cd02b11bd0e861d0891691130dd4372862c8ec71814169465b887a1d8a2a1c7e706e9112e1ba84230ad90e8622588b311760e8448c8823071a057c4448543011a02240bc8a188a871a04433837909ea0e14252c29111a9112e48c83a11166112c51d839d1171112e04383a10d76022c16988b311762464411838d0d02291422588c311aa236432d8377094a1b142a1465b8bf20ddc1bc84a509ea0e1432d86c50a81236604386bb01160b4c176838d0d020dd4372862f11b1112e045808d01a61894043808909ae1c842ab81cd127a23ac2808f1f1de23c6c7918f210bf2112c47f4a45916622ec1d0891910460234044817902be2866461893d1432135c28081cc927b0234390855512791da63b485fe923322ec48c88229487182c520d14b0d9128ee35d808701160c3c16942058716081248cc919074222cc0af838d0d02078c444837706f212ac27a838102f2023404488c71186135c0e685550ad224f42c14a2f8b36))) (q (ReplayFast.packedGroup 6 0x391456f42b3856640f2899c69b0cfa344e2d18d12a1570f6c855513187ce08aa897c05f07de449601a822ea23b046c88e512385ba03a483f51218f7a2d6a88ec3db051d446e10f8227006d43f60b690fca22f1a7c82a51158c1e0aba407c4d9101d36666cc8b2ea21b0d8c58f510996c60d8c56d46f389f21bca159d0270fe90abe34182af0dc2411c73d87e3084218bc1569102855f0abc3f187bd0dc628bc15991029f8b3eac7e28a2e94af295c3f0477d8a361df2847c54b0f65322e2b2908e8f972c0c1c88a70856f0f8464542af8b3618bc15782b70f96440a883c6831e7914c60998531059536c66d891038b3617fa87fc38f072a2a8a87ec15f0a2543ee55c86308efb12a43be50f589522aec6f350f1842a1ffa876c6831cf543ae2888513092e15f2874c4a3089d439e06c84bca1cb20d43184e19892638623d3c4d90cf915063d38540a06f0f7c250851b206e33ba055c0ab00b2069a870c2f30c5d437e24982fea1bb42a441a9052a1b7055c88944298992109c28d83df0942139c22784290f4502ae0d380ed0155436632987ae93c313244f05089a1122c2c1c88a76a1af27bc1b38ad4a1a71a445c250d1872a0bc43dc50cd85e20aea865c51b173943261b28a089fbf057c7ef4bef8a422fba863cb1d166e146c5934b1d8a42147c58e50c58a3e2e02861d0b1140b0d8c1b28a04a08341042734a2586c60d9451249e9810e023406480d313d14306036806b02e542fe035806f050d42f631285daa17729d41c88b06a173022404381a6a16328541b08b6e9b9f373c23750af87920bfa648c60f1921317e6f18c5e889b109c22650ad894214842c050ab898e08d2854c6110c59429e5ce836316c9429630785fd0ca21b221a3c5e7068d14fe264853e9f63322c55c8fb08a4b133c29250a18a320a3284cc38f072a2a9a847c6030d5138b628c87a493c7085410989e28a4b1494716508d872a258a844c38f072a2aaa842c69d0b4a19f2841c05501de029a840c397072a257a83ec365141d41e67e28faa86bb12841ae50738aaa134483950758d3619f26b7c6811add3fe63408ff8a0e708d43d2906f87920fd27ebc6811fad41ae2aa84d100be016c1155019a03240f2833c30b05ad28ee51d87c29e4f3c9c4a8839112d141961c78397072a255a831c395042a401a82fc5db0bc21794125505787ca1eba50cc51b143140e630b86930d8d40be26487aea04f0f943cd5023811e0a2c16a50138a3a2e5a514c3631451404632f86630bb53f962ae8fe48cb30dd440484230eaa0d0432c85509e2f3c5c3e1500f86c6262a61bc521186d403618a83ba955f14845574ff98a4235ba7fbc69d06b51ebe34287ae9e333c645ad4ff58d3e05642884ff387c613b27f7c3150c8d3fae34c8f7a9fcb12d42ca4f1d8d0a3c727f0c4b50c853f6618b80da9faf14646b74fcf82b23f1e123869f06b53d8634383951ec102be02b80ae9e133c244044fb986c6268a7dbc66f03a53eb61ba843d1e813dee2f481d29ec3085473d4f418b42185c2fe4f3d8b36112a793c3990726299a6e5cdcb10113c8e1c7839515393c8602b80a89e3f0d8c5864e479716391c56c4a2786ca289a78ec51f1add3a1e1b18e869e3703c40544f199f8a40f278bc44509d9169e1eb85a694570d8c5154f0f86c228da5f5c36317d5288e1b28a229e170d9c4f94f098a962b1a783ce9d0d913bc68158b469d57185c4578e9d87360eea74ac36317d13a462508ce69d130f3c24882fe9d0f0d845274e8386c2253a73fc56b229d39ee2cd91269cef1a6c2f04e6f8c8e0c2c2f84e6d86ca284a734d03d0ad60792732c3651421373e838848908e1362e7228ba4982b373c60a44c58b0613147d54d859b163612730c6810d062cfa72ec3551c89370e4428dc31169396e3408687115539660af816d0a1d395e1c48bbe9ca70e3c1c48bc09c9f305c1b08a6093eb0d9c4fa4e4b804208c2723c36316c139161b18b669c83057c2874e3d89b200da71dc4ed09ce0cf44684e358396036a6c7c6511f551d9e2b287f50ffa1e7c25587668787363c1e14e318d361432294c5291c5b1a5c2864e2987c613aa582c2590b8925ce4b983931609389e308906897e70d8c5f94e2381f6130a70fc397071e26a270dc97907262c2a70ac52b0a1938462648e059b7613a2700c4950c4937f66e9903c9bf30e6c3644df586c630223b7c76f033937c62cc844a9bdf12a46734deb880e170a6f3c7e30c593796254862c9bc71a4c30886c69ab7166c6ad4ddf9bbe311234ac6950bb5377e3088c409bbb0b9c6614c618c1e185c6304dd989b619f26eac5190a1d14fe29f902309cd374e1f1879b0fe9319e02f83f098b3319c2b58c589b9f0d841b18a5e9b97152c5ad4dc58a3a13b266accd5168d370e1b188da9b7f0e3c330c661076d36ee22287fd207936e630790689b6b0d8c5b54db1887a20643644daf86c631d26d5c9d7024631226d3c6810d0a2c9a6d1c611115d367e0db80da9b3b017c16b4d9986c630026cac389072e264a6c7c389072e265a4bbc977071a2bda3e5c7cb0aa128ae1b28a2a9b170e5c1c789a69b13048c4ea4d699ad22ba41c68968933f36241cb838f133d36264b6839315f936164ba8393160d360618783ba9aff007c1544d7b836e079a6bcc123117926461c48397132135d61c48397071e) (q (ReplayFast.packedGroup 6 0x144a414c9c90d1e20ac4a38829046e260c12389c30b3218443fc85c50856153c40c87e51bc6368c854862f036a0b7483f82150e0225ba8f8cdb9138947b685183baa3d70c548f389c90d1e20b4011898323d617944e191ed050247bc1cd8993138a185c6d8828b05220b444ae51ef82ca0d528f6c3150bca270c2cc823723d9448e23c81b5224547b634789c50c2e171421588191d5547ae18a864b0c8a0a2424780f7039e036a8f4c42b10313c9e1cd8f26a3cf27048f391e3138d479e52c89c30c22479c17683070c5e25743f187bd0ffe08544b787011305479e52c89c323ca206474e8da2a3cb18442cc842308561b942b68cc7080a18b28f1c5e91901478630791cca3bf20b40118a5913860eec1cd81bb0fe2271c2f4864b237a19123f8c7f11b4541fe074847920fd47362cd8423087a47342a84381981a0e02643c6af190d477602f8efa867f1ef43cf86e10ade0cfc2755041a212391c8ad84c90a3a41028edc73f091614328ecc1b70315475e1ad88daa3ab0c2c11946f98c061be2832c62d20ca2d4227fc4ff0d2e1a7c46d44ff89fe475434f88b4a3ab0d8c34f8884981f01bc036835492430d541cd81e4919f0ee414348a38aaa1af227fc6970d3e236c27f869b0d3e008c4678527103e15a429081a120a522660a0817289ff13fc86080250032075c0a044ff8d3e1a5c27f88da9123048c27644ff89fe1a6c49080231146146406a802520a61ff425581d70b0645842b588911132155c0c587da9243008c28c869b0d3e233c82987f50ffa1e7c25581d7117a009400c81411042048c6e2858707b63212462c69f181d008e46280230a321a7c815892100e201bc036835506b60e6c33d8799022b15a40f240238d3e16dc038806f00da006401180271942144c332867b0229474e0b681f28cd719e4335835aa3a30c941af51cf8f7a1b8c3ff91cda206082414582d0a39718141878644a39302a416b50658892451a793c2ed0775387e40282309c37387c70d47f98d261fe2401c2df10051cb6052872c8a63158c29840e1a0ca3c9a04cc0e10131067e2a9819e8fa715543e94e618d0e39823b0c699118d11ae341904488d311ac35d8468822b1a7c08a835b0f4e1d828e3c7330dde001603b80050475115e0408456a38b1a0c37051c3861a036a8e0c223202946fe02e83eca37b03ec8b24b5982f22d628ddc2090add32e62978cb8a3730e3437051b78c4e190a8dac51f0a4230e20f2c1e5207911be043808d08dd46ce044808d053546c63d58ecc82b7056c2898b630a2146368c0918ca35f05441ad51ad82b23fd48d4c67b0f25469e200861d1a01458e336866f0231456e8538adc837f15640df4aff9c8e19241b18add15b6456c56b464995fe429c3249162831315640c451a3899213aa0dfd167053606fc0e180daa3431a742ef4e87a18a3a1a099c563026642e28cfc1b7207d06264e98189006d439e06580d709793d4626c83d88f4f1a7c3d34f3185520b52787cf0f1635288e5118afa9e5b07d488b42bb85220aea77fc38714c9067e2b987da830b14844fc404f833e013c0c24dd98caa1b2a097c69b1bb1018609780609df702348cf4ef39de63d4477f82b51e613bce77982ad05723bea779cef305623cb20c9c39d0701030e061829e81c70334873404f8542013c1588192808f011c071519f879200da5e3c5210a3e2f1a8cec30f05ad1b461c486d0853317e414c5139a272010a8cdc3d50635466633d81f2a18b1484862476180da00da29cc761223e14e41c04da78d0e369a62bcc57103d465e0ae835aa1bf093488b4b63892e0a4a324cb630ad62d9226fc70d0e0619220c4c55909be06248cb90df0535465e2ac9167054a0bfc0c4900898971abc6254187830e0a928c2c64b230a19128caca3f0a36293a8c9d16916dd28961e3918a93eb28944fa8afca3232fdc1ce8bca822b0d6c08a867ca31f03341d4518d8d3e3762095c12b006d462e196832f006d46260e483a8a3030cc48c0515980de4562560cac10a362aca8c3c4d722cd461624784bca3030ccc01b517f891a12f28bec6270c9141868308042999b019c66651618942161a5efcbe30c2e2f7a513ca2722c145ee863836317dd2ffe5ff8c04a2f3069c0e5903ea2ef05647fa850f09b20a4a8bad16b17ed27ae05289eaa2e705641aa5171826207c2865d0c717de0d8c743d0cb17152fbe5f78bf70a3630125f7c51f17dd2ffe5ff8e869f5f0e747d7516b947e0d845935169873a2d725ffcbff0ad6301271ac1d51c691cb62b2872ca2cf156414b516396be2d8481b8b629d0f2fb45ff903717ed289e7438a271809458659b89f906ce2c028afc39d1b45435e25090d695ff2c0457f8afb15fa456e2b59036a2b301b406a914587520d52858ca052161435e1ef851b1f1d42c68588ae69ff72c2c5a482f71401281650290d697eb45145fa47418e823fea8abc46d0e831d0421a9000a2ab1a6c2ee46018516180285dc55f0d79426684c90ba8c03107c3004c15982a2d1a8a8c215042627b28a7c5f50bb545263379028a28f166c2fe4dbb87c636ea6e9cdd31f5536ee6dd8cee9b6b36d41b18ae29b6b36d4583514586c62c928a1d11b202920de30788372079450630486bca27f2b4410a8b489bcf1ef46f3513b8c3a191a2a0c541208d44de30682aea26b12dc25780da9c8b) (ReplayFast.packedGroup 6 0xbc90183f11c6e35c46f08e1d09ca0dec470520b9186481e0e883a89187480428c865f0cca47944619203240e1444289849723e2036a903c68b0d12146432f86b70d1a19940ac920b240e143424584990c8e0c5486552078d6e126c2468fef240d482e0ab85191186480c8f2920101b54826344868b0cfe39ec61f52078d161a2434690caa40b27240918c3aa407197c332802f01a6359c28981590741230e9008519023647c446191fd23b747c48f2865f0cca476c06d48c38d721adc85c89d31186079a900c1e103be01ec28c811b0d121a2c34691eb219547fe34686890d16431c56082151b9f30fc28d8c5c986f147c61b49d38d721a2c35b801b005e021c06480d313a60fc46e784bca3fb1adc32191e50cbe19947ff80db23f7126428651f780a617da8fac68b0bed47ce06c86b7091a3ffa8f8c65f0cca06f40dc8510951b046c35c86890d161a3485c8a8d121d479632f866500da01c428951e38b02190a1c2c32705220e128e6c5f522a9463618482d68a8b0bb48e643d587aa151483850058d06401268acd15052d0aee1c582baa1f71e6c3b646ab803e1aaa536d18d006d160624d88748a4b099c13490fb0add131e2cc8ac70f8612ac220842307c2131c2c0852514dd16062638a6b099e166456387bb1f6a111c48c8523228e1f741f783c71c8215a481c8a748a4b29ac3fd84a10a4a14841a48a768a4b414c20c858114ee0fdc2b48524898f166456384230ff61f0c255844507c2131c53785298a364582263c4c70a3e1eb453b44c78b6a33bc273905314da131c53b85730e421f3c2944f079d56099478351df899e471e34f81590a25228e34586af114546f635d82d2a27344e41e480428eef133c3bb514b96b6147c83c51479232156c291911f80ba08d286fc49b0c4920662b1822a8e2712d438946c9811646f2327c2e7047d17f6364843d0bfa4294327914a8d9320641ba864d0d9142be1238282a14317a4356507f8d0a1b82832ca55140208544f64fd3841e084459f4883925a220c10a88ac9d5700fc75547df8d161f7a796c25f238d3c9e01783ee9e0f469417d4eab84ca01da6fcc6bd08be18fc07e84be9bd712248574d578386062a6a9c5b503d608ea691c1c71fa5342e0fe824a957308b40c189c78656016c0f949c58c5a342c8a349c38c0a0b424dfcb5f06c62b5a4dac9a12302445a4d5d18b006e049c0f949a18b460ffc2ef4993865620b679690de90471a0c8278651224d1b1e34886170d8d1f8633d866f0a211d4e3078de7145d1b2e1cd87e3104514e625183e1055f18b455c856c84db251c4d0826d0a721f8415789c90ea61b2c4e34753862a17a4356817105111b2e4e186110d960bb4183895d138227143a98d528d970eec1cd8da3103247944e042af8fc2270c4a389a104da0abc35086ca905304e40f842af8c0a25744e089c50c2e1d4c40a82ae8fc3251c136853913421f8418a85e5201a0a0c0dd824707591f864a389a104da2964365c9c9138e270434789c50c1e1b2c303895d0ea61f8c40a862f1e4e1f523a9c6e322060a444c946cb938e271430789c913821a3c4d58609060e0eec1cd87d5102a20643de86e30dca419229cc9a10d96270429c8a591392260c3a989c7048e1a3c104882905da41fc31787e11f6a37e48b9482994b247cc4e447538d3a091c30283150bca0a1c0288165046607e41ad46cb938626841048753138114e610489c10d96272452c89c31052271c29c87f104f63a72414c5e903a61ab433791d28d971b2c34789c104123f144e246cb8d761b2a3a9c7ff0f763ed415789c709c71fc47938752855f0c5475589c484db26844a388290412138c4b782231382257434182af04da20b44e386450bca270c3ff842306ea0e2c4c9482d928e2704104826d20fe477c78389c8905741e42b7426d855e270410482ed04f60c5413689c720fe1d4c4e1862f0fc61ef42a885970bba1a744c147538c22348c3ff4539989e260a201c24706a90abe30589c1044625741048403138614e44e3860b055e2712365c5190a3e26d409c878c8a7329644e4868f201a17940dd839b1059100e20189c7062a40348ef839b1aae2722201c6930b321ffc3dd84030b861ef43f184230ff618b4317840b05da414c8ef89c889c720a44d089471326365441589c709c6478c4e444e38412260c80683270d1e27040e7839b105a17944e185991bd61b2c2b484e30fea3eac28c851f136a133c7fa44e3864e1a1c3de8753223e14e42b88341098e138c4df83db023626d42aa822a9bd71a1c40a88170f7a1d4c88f87f70ae20d0426384e31f560f6c08d90a11369355e2cc868f0d9241a440a88170f7a153c6f58570905b0c5441680230c961914247860b01b61b2425c881513561ef46ab482b928e20ac4e48983138241fc347820923ea0e6c8f886c8a3eb08248b98237048e1fe44e151f3a0fe3c1e3478f0723e3205440b88190f7a1fdc372856f1f56104431651eb82b205ca415c82b128d479e0dd91bc905729644e182090c2227048ef87ff05da348a414c9a1128e479c4e48681138247ac41482ed060e25744e3899310561f8c317907f8c1e2712415c38b0dc120a64d089c1128e479c8f589c71052260c1408283138247ac8f391ef07360e8c4e489c7105a008c03d85eb01b647c434e85190a3e26d426781590802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba486a814a835b2d247388e67095214ac59b414d8202441201ece7101f2046c35c865f0cce1a2435b868d0cca14ac01e90b10f0e41540dd81e720420c8c321806f21721afc7ff84990f3100f60b8852b0cce0ee43c3868d13de2b747338ccf0952099c572803d1b2d02f62048e2e8017002c13a827b04fe09541a2811b0cce445c05e8e5f1b6e05cc6648d9101ce46ac37490b70e62385c1dc8cfc817b002c13a8667222e09ec13f82550d12059c05e81ad075e0c542f585b517fe0f743248d77029a34c2324c2e710350f7606081b1103634c20d6c00b04ea059c3339117017a14ac13f80f9068a046c35c86890d1a19946e181ad09fa0f745e881e71af62e2c0d482a50c922bfa5e8c11b0d7242e40e58ce2903708fc39990b720161ba45e88c9f1a8e206c6964bff9b4a34ec05a8cb697171a2c344868d1c8e0f8c5d28e5d15bd2bfe69f8cbb1b52381c71580e71bb9192634586b90d6e0fac2fb8059202e11b21eec65f017a0bb435c868b0d6e10042488ac907ba0fac2fb805908d90f76344868b0d1a391c35c867f0d6e119c3248aff22d236fc4618e0705d70f9458d41ad8a561a2432f82750cce445c0b3868d1b8606b43458e4701f21ae433186b70cca145c2f08569037a17ac0f3830b2172338c249857905d60f6c2338aff07c6230a175c68b0d121a34723867f05d64224822902f18990bae34586890d1a41020d6c0f90d72198c32f86890cca18dc2f585cd0a2e380c0de90b903cd02f60dd83b90755002e07c82ed068a046c35c865f0cce1a24345867f0d6e1a34332800b21621e1c82a839b037601bc81080bd0a5617c451381e70ba242e46718799092615e42b489eb03ca30545ff858322d636fc3d89121167d02f632f86890d1a199c858905500de1e1c9038ff52415002e344800b0c6e17d2005c3b90cce1e1c005403d861e08b2005c34517f602f40058e5f23e2479434485f10bea407c200840d1c85002e1a280bd007a2e2c5fd83b901f2198c32f86890d1619940d6816703ae073c2f885f51ae216d418785e10a2e417c685924f0926007c01a8473014e0fc400582eb17a21c5c8b68cbf081a0fe41ee8e2a85d735042048d3e835b2fec331865f0d1206dc0d682eb1ae31a2490640bd97f60ee41d786891ae205c405e81b7035a4824906c0710be217d4200901ea413198c32f868905d717842f841ad836e092c01881d7031502f665b868d194602f46858d45195e329c1bd833d15a502f666982eb195602f438a8bd1193e14043628cca817b02f484a81ad1a8632bc8798ca69ae32fec32f86890cca33248f291f102ca144c2888497203e17d21a2c3451ae24824907815924192e2e344868b17161a2c864868b0d1a2b62908c36515b9483e08d85191fea482c0ef91f123654836344868b1d0d2fee016808b0036021c5fd84a4a367197c33285110a26125c35c80db236643aa905d1f10d121a3485881e702b203cc0b94ff58d72197c344868d0cca42e40eb90b102b23fd428984971c69482628c91e4a407039c0728df2a403148451c50258202052a710cd8d0c8235f26b8c1e3068a199c344868d2162481c3c349e393f22cbc1088a6e841f278c55e820f1491193e3468051046207dc11686b7009a031416944b38d121a2c71043458c9e12cc33386890d1635c40f183450bd6174488b8e86868b40940f1807923ea38dc1a284111ccd409628c811b0d121a2c34681730372078c0ef90c723d60e848128ccf067a365c20a90cf9c6e017c8fa50258d1201c470e85ea9c4348246234d719ae2193c25985190236198c32f86890d161a34332817323ca078c0ef90c7067a47ac28683a1065215fc2f58e0307761b6c73b8271194e383e6c3840d1b19380e2c082751ced373632f866519db0594289464f8c9e01e467691f51ae3059428c865f0cca144a676c64f00f601ac25986b90d6e33b471b8407082239247338345091612fc0e8846f226933b6327807b1fd209dc676865f0cce1a24345868d1b061394707835b1c8d33b633391170d121a2c346833d1c8e147c5734cad882a105c715477b85d20b6c701464f8ef612cc12a851902361ae4344868b0d1a05cc0368cad1c1e33b428f8417151a193c8fa850900be35c42ca8d8d067a431a6b8c173037201b424590248c9f1a2471b8e2b0bd617442e6848b065203ec2da8da91c7238cc32790b70dd234146f4887f1ae1193e32789351c0e1f446e64d5d881e3892676c51909661dec32f8665082e103c71f83290a1932b608d851919591dee28c811b0ef632ec656c4e51c1e05ca3bdc68b07d61dec6538ccf0966146408d86890d1a05cc19e90c703c247ac1d08cad00b233b2656c1b9195a1a242f58d5d1c3b100406d4d5d8d160fac35c865f0d6e199428683290ae6455a3bdc4b30d12333c2f585b504aa146408d86b90cc6197c34586b704e209ec0b98cab196601b40dc82db1c1e139465d83eb00be17dc1f88cbd0bc20ef41e48cc108fa0fe43bd9095126a357465786c908d9383e344868b0d1a05647234dc988c20faa6aec0570d1a08ec49a81e9219e32ba676c5f708c232f42058cc491c31a245d748c38d122e92005cd5d1b9233b47108e131c1e065c00544b39186078c46192010a32482c8f288e10966074406d4d718d8a381a259c6b90aea12cc2ca48e18a321a2c044808b0036) (ReplayFast.packedGroup 6 0xc3c85881590d1a1a24858865f0cce424c1ac4a29945227ea671c05502811ede02c868b0f6d33763458dc8996f01740a04ca3882634fa609c05302912f460a08c9a971701648fa4b0187920fc257fc39319cd2ad679582671d49030e2be80c301b52a3620684051d7d287e00f89ff806a0fc241ec363107923ce2679074912b22541b188f290d721ac44b4909862a091c0b58286911704f448447b58f6a222c1c588649217048c27549098ac642e247ac13121712386470890a90db21941b1886c8deb1bd43b184dc91c3324448448c3894e161a435c36311e9200e043808b143d1ed61c4839510d51bd6043808b0de91d8e00d802d23aa08c2330c3870cc11a9635286bc81871abc06980d1011a0224061474f8c0e3f32324cab5094916b633786790bb5150e123828689bb021c0458762874b034425283a4816f19bc05b44c78e9e1292235c4d703990f763e7870d08d90bae111917083cb00cc26e87451aae0a5a0ead07916a1072e07780a8829b088c16841218d02150a080cfc1058102d61f28b50807b333c3248e66801704840a6810100160d1405a803d11c102d61a2800b0202053409081cb067a1a240ea817102ce14ac01e85eb0bea16d405a81e503ae12a485341e58d121a2c2549204816b33146c68d4704e202d46d941d5868a002c080814d0242072c54686670d12397c6fb91f123ca18ac73a81e503aa0f741dd878716dd0756344868b03aa077c5fb8123135107968f291f1068a002c080814d0242072c546811b0d120ebc17581e507ba048c0ea80f323d6262a0e5ca8d0d121a345a481cb03c22cdc23584a91cbd12ce85985ac83971a343448b491156072c585846b1cbe37dc8f882eb0c560f7473a446b8d161a243468b27167e14ac57f8b3683971a2434688ab03c6073c0eb8b3712f2036c346868916922cfc35b81cb1a9e15a42c187b5168e11ac8f08d3283971a2420085ea82430404546800b0d121adc3468647039622ac09083bb03be073c1eec6db01b612646a74121801604040a681cb02420f74005810103961a3434488ab0d6e191c3058a8d0376338c06d43dd8d121a3433383dc82431a24346866702420f763c38ae685d737dc1d98e1682431a2c344868d164e07544bc812103c203b407980dd019e2cfc35b864707c632dc12a85e505d601dc377839f06d90bae35c868b0d6e325c65d819707d63f6c651846d1a9e151c69e41cb8202072c19e833b0965079619e814d0202002c32f86670d121a2c3468bf71c8e0d84175916a839704043338689024607944e781d70396230c1d4878683cb0cf419d867f1cf6048c0058101151a1a240f289d485d741540ac827104ee131a0f2c6b70c8e075432f86670d12079471a82c500de475a0f2c6890cca126424d8799175906b61758b26829b002c35b864b02020d145e886890d1a06b2080c00b068a1adc346814d18260f74080864b1ce2399c584852b09522c02080cc130d1a05341ee888d0016197c3338cb704aa200c82a81590f0e0da41388277048e1d5c26381e521aa03b481281011a6d200e3468ad487bb304c0a6800b068a1a24345868d07ba18a44ff803d1c8e2b7c401852b15ba2bfe2548a73957633aa401ce5f1bee18ac1d99068807b1a242fa85eb1006059c72f8df701d200f24ffc3dd06ce304c005834513fe1a347388e67095214ac4fc49ff868a29ca1eec3671826002c1a286b70d1a0f7432589ff14e739c40b88aff04120a221eecc130cbe199c34683dd15ca35ec82a43dd8016053465b8c130d121a2c34685e507ba391c56f8ae10d22452c57143dd80161adc323860b029a32dc2f283671826197c333905502b21e1c037827104ee34b42638049020232cc69b920307ba01da263cca724062e2a080c6b705ae1a3466e810102961c3c80586cf0dde341464b82b9013229cc2638a7099bb1adc16b868d1a8e327c66e80e90db20ae43758a710d9e33f2696c1bb010e03b4671874699fb1adc34682d719ba026415c84c714e52e2e6538b8b1a5932de32f86670d121adc34690b10be217d482a85cf0c8d304e1b1814d0cce1a2c6098b6711ee2fc43c38123134607540f24c13868a0cec19e88229007197c3338d7b06b5079632f866720aa01bc0ac81bb00160d1435b80db196e338c3238d7b1b7d0536005865f0cca05340b881650a2235c4289414d80161adc1dd8cfd0c16191c3448345075e36fc2fa82550bd605340b38e5f1bee33240748da4829b16d40a68df3196634dc05a840d1b4217446f6414d84aa0e6c0a68cc51a8e480c5c5414d868a03a4401874d0dda304c36c8c9f029a07926dfce711bfe399c0b880e9199e09a46d2c6d9234a200a6bdc6890bea091c2f54d7183be078c1dd81bb00e213f428491b29a9f197c332818e9a770e6c08a4d318d6e022c04382d3094933f600583bb07360d148344ce3868a197c33280d719c639d436d91fa99c7002c34486b702ce05c465b8cd30c8e3a0473585eb080210347264cb781ae197c33286db209131362f085ea97ff24f4252403d8b6a095432f8667048e36dc1ad82db047e059485b8cc90dd21b62005c345001600f45e8ce71067a05c457f4b8b8db20f7608083dc95ff399c6cb8ccf1037103420990cf1c9119262068e48807b002c1a28e710016399c1a2803d04aa059c0b88d4f199e040407386d907bb)) (q (ReplayFast.packedGroup 6 0x2040348ee300ca080482f8eef02323cac24282711d0a14dc76b86e91d551f5e04081531da606ac100876f00d23b8c3eb8ee708ee03fc88c47d78ede02040a98ed304020094015801101fa43dc06d476f8b6a1cf60348ee302a63b4c07f80250056004406e80e701b63b9c24684891dd61cf4772471580d23b8c24282e182a63b4c04081ab01fe080488c4119a2c616b42ed86770231052e2458ee680d301a424b8eeb02a63b4c23981b309163b9c07380ff040212444088ee480d3004438a8ee700d20b8474240698ede3b743e88033052616d4100814b20163cb4034476f8e2a3b9c015801104191c5638a8eeb09fa3ba400991208e633bac393c4fd05311c560738033052616d426d81531da6080407f8cdb19b206cc23c91190102003c76a8ed9022e0b920a5c1531da603fc0a5467d84c23a12152d07105fe155c1524623804a00ac00880dd01ce036c2478ee685cb17542ec867c8437086c12642e1804a00ac07b87d6840308041708eef05ca16c68958eda86e7136c08c42e185c2123c24c834b9dce0b8e7648ee285c30804012802b0062004406d82a91db60b6476e905f0c460c5c12642019db20b8476d8031055107fe66d8cd903fe08042818ee9006a007c14980cf082e3a1413b814880cf019c07382610696454c17181b11da6059c14cc4171dd107a676d81e9036f0b9414c40699f9a3b62008c76f06e63b9c07381b71dc601a476c80d9082e104c7748ee11dda3f6c27e85b50b9a14147758eef1da61c54174801108ae3b7c0e08ed485cf0b9c00840e781ce1dba0dbc3731dce429c0db8ed302d20dcc8678ee6836f0dcc773847700d23b6400981b703763a1476a8edf01ce16c21b9c3730edd1c5624187151dc50dce1b981bb1dbd1c56243847f1dde1c54772437386e606e47694715879e34221b9c37300d23b6438a909504c201a476c8eed03523254398834b01ca3b5c76d8edd05870b0c39346398c72130a101c203055101a603490d506e5033606c80cd09851f46072876f80263a1238bc035052501a637487171d0a3cac034471780d23bb413a82711dba3b5c1bdc0e51d5509061388eec843709d477641c781b2189a0e2c5d1049901a60dd8edf037a3bac0348241043501a60dd8edf036e3b5403480d901aa034466b81fd1db60dec71a81cf1286285c1c9876e80d3004c7428eed00d223bc38440699dda173c77780691da607140e38e0280d33bb42e78eef0ba23b8c2428e8500d206f477540699dc616d40d480d921f21c5c8b6840d00d20fe47738ee508120ef4770845305fd16be37490d50b5d1c261338ed6858b03e416246c9881a3b8a362cfdb10250bf613b90408483417c126421b8d8a3bba01cc2411fa1004e776821b1dc6004c01c8ede843703cc10d8ed904ee4104120c0210291086e0798fe91dae086c12a82411dbe1cc4399900b02ca3b4c76f81b121f1086e1208edf01e605c460981491dd23b840b280211da634240d88eef0822411477340399f1e3b6410d8ebc8027004c77782fd1db200e41d2c48f1f810bf607982fd1e56052217ecf2b003e093477685d10b9e3b8c0098eee8483090401c423985560bf210dc0f31fd23b5c12a873122a61d34399900b0e5e24bc13f8edd07660b9c0f580131dde086c76d823906e706dc0dc90211da908e603586c91f81086e00980f31fd23b5c66b82ad20a20bf417d837301d2222201cc0f31fd23b5c0f5806b03761f4476d82e10072095413f82cf04721ccc80580db01120e9476a8159204100e603580f30fa23b6c1708fe91dae07ac0b88c1302923b8400d803910fe096476e82cf04720ab4397837d04361e441f189de8483090476c82770ba2202a120c49109163b9c24b847300d603cc0dd81091dde09043848edc84830ba40798fe91dca02147758ee704ba03a476b81eb02ca3b4c11c909517a504266848499005e036a008c1b100ca003c896911922a60044120400f801a003c08445b9810607bc65885b91dae095412f86d71d09448620b8e84a20b3b4c1a88edea19f102c774423b83da0b8412d823aa167103477350a7881a3a1283ccec90e75068e86a81a306a241d687c8ed28347068c82fc5cf1dd9412627e8ee88e131c240b88ee108223ba2822c2e9208a3bb40d78d431dad4116399900b21f141062e8880b0525409603580f501b540860828ed29fff10342078ee70b163ba2171c08305c644b2409c4131dc10f361e688129feb01bc66d8cd91d5601dc76b803903ea010401b83cd1dc13f362e88eec9f833b247734f2b84ee3bb2009c1651da63cac76e80131db23e3e13b8ebd82e23ba40798c13080e3b82009c2df090a3af42e0823f0e661cdc805916d0026052a795c7091dc205c42038ee89d9310342058e8502e23ba25f0c27317c20522701ce031dbd3af612b825f1dda3b5c7428ebd035e3b9a75eceed081a3a140798fe89bd7114c6f54e7b88a63b8272ed09f1da5381e66d8cd90d79380e3628eea9bbb1b1476f4dc99b923af42068f8e9b9310142048ec8829b1814185814c95d334dc1c5839115d136fe5b38da5873a2d525abcb69073a2d5a281c50309f619f22e3c5990b8d35ee5fb89a902462c2a3c9d1810f2535c60ab817282bb05746abc69f0a21061e2ac81869a6f0e3c1ca8389150d34b62b2846699fb058c675c00b1935339e34686890616) (q (ReplayFast.packedGroup 6 0x1c77184911dca097c24b8eeb11ca1d2408c8ee709323bbc3158303075e00440a583a91dbd052e03380e71db20b6c3e880131d0a018c0038ee309223b9424b8eeb11ca1d2408c8ee709323bbc3158bdc80d301a403380e71db2004c742825f0fa21bf208cc3a5000e3b8c0098e8500ce039c76c825f0fa2052c2da8fdd1dc2010408c85c90f1504660038ee30916052c2da8293077a04647728eef002201c484b8edb0bf23bb40348cdb19b210bc22384bf0d8218ec2c8414b82323b9477780071dc6122c00880710296425c76d85f901ce3b640f7806900ce0b6c0098e8504be003c49a872f0e6e24bc5e283c5053a186c31484bf088e10c429a817b02a5052e08c8ee5010a052c03380e71db20b6c3e881191dca02140098e8500c601a40038ee304be16d47ee8ee1008241ea0a5c06900ce039c76c82db00263a1412f87d102fd04660038ee3091601a403880131d0a019c0738ed90fa2004484b8edb0f9e16d46f585b91dc21054774850509fa3b4c0d98eea80d304640348ee6823306d4775806701ce3b6416d87d100263a1412f81190a6e3b7c0038ee300e211ec23a8eef1dca023436d40698022001c771807100d23bbc240814a80d306d4775806701ce3b6416d87d100263a1412f81190a6e3b7c0038ee300e201a436d41b5800e3b8c038801108f211fc773814ba2023b9208cc0071dc614247758479090e052c77340078232039c76c8ec91dce06d40098e8500ce097c16d823f216e1ba439b916d0fa201dc00383f8836b17040a5411988fa120c77281191dd5052e1d28eee82333b24773848d00263a142048fff1cf612f2073c06f00ce004c742801101ce3b9c8808ee502963b8c13481188297039c773806f0022122c06d802f1dda1744386411981ce3b9c037806700220464775848d212e036c76d83a51dde17e40a5848d00263a147ff84c282973bb476d87d10c52187c76b827110b504660738ee700ce004c742840f1dda0e947748eef0b620b7c1e0847d010a1f440098e8500c644b489483f905be1f440098e8500c61d2c37485b511de3aac76b40e79dda0b8c03387d100263a1403185d117aa1c9c76b8eeb007e099423c80e71dde07fc16f8253036a1f3c772808520f5039e2e8801109320602033cedd1dda052c1618ee700ce3b642e8854680cf004c74282611dba052c03881190022039c76b82c71db624d4397892f00ce06dc8fc8ee4836f039c76b82c71db63b7408c89350e5e24bc033823b029601c4776801101b6215c2e68eef0bf2216a033c1ef04760b0c7738edd0296004c7428473092212640338ee51dde3b7c0db83b923050b1e1618ee71dba3bb40098e851a3e204a073c2c31dce3b740a580710232004c742801101cd08ee1618ee71dba052c03881191dda004c742801104aa09ec13a8ed71db2039e07386e9216e08ec5ed8edb1dde126484b40e780263a1407391aa85873b740a58eed00263a1466d8cd90c82122c10d84c30b263ba420a82e0852b12fc10d8ff082970d2c7718eed0c82052c0098e85081e130c2c98ee883d3454c5e6414b9dc6046477680131d0a052c0f482950dfe42ca14ac295061e3b2477380131d0a1024770845d0976156c1f542958232052c77680131d0a0c7c32090b28403004c33e41e982323b8c0a58eed00263a1466d81e904020c7c31e878304ce08b476b420180263a1470382cd0e1107a677180131d0a42cc08c814b08e6035c0698eed00220e94320829509123bbc18f8eeb1dca0aac32081e91db20b1c76b82c31db617e42d541e987820fe43ba8779125e402c0f481b5040241d20f4c24b1a1607a2163c2ab19b62f6c0f5872f125e17d40db86a9058e3b6a0a5ceed00263a1412a827b04ea3b5c76c814b1dde2f6c39b916d081a3b9c24488e91dc9052e00982e91d0904660098e8502963b6408c8ee30b823bbc174c3a52165046677685b502323b9c320848b09861eb42f5411980263a140a58ed901ce188c24b84991dd63bbc17484171dd2141408c8ed28c47004c74285b50d8916c60d981671da5060603880db005e0a4a0a5c5b51dda09d40a581811dcd052e2da8eed04ea00445b982e30a8e052a01cc0f7007106d60d981b52209151e776827503fe071229bced30362397218dc0fb06350e9624f8eed0e760c6c77480131d0a10542078ee11dc60dce1e38d08863718d4247812485c337e4770421b897e1574261420186a237720d5c1ab08123b8a0d5c1c51dd9054e81f8ed4810303f48b24069801e00b400d802f011a3b94776847d1dc617345eb400f802200ac012803300d23b8c0408ed5001e11cc241847d08ee3bac7728ee70a8e0c6c89a8d06801f01a4771800f1dd60094015873f1f8103fe04185b0801f003c76c803101fe1f4476e873d0b6a086a07fc0ff02a63b4c0d982010355003e0348ee305c23bbc2e081531da606cc10080ff0e7a003c88c42e182a63b4c0d9820101fe188c0d5d1190062020c1548eda823306cc661408185c2046477780811db2054c76981ab040200ac008862306e640946618e8486e704647778069074a3b8a170c0691dc60094015801106e63b743e882e086e711cc23b873b01b504660348ee301023b642e0873d0e2902060ba808102a600c408c8252810305d40a980310102092c08cc33306e502063eb8edd02ea1dbc0a98ed30356) (ReplayFast.packedGroup 6 0x1724297855b0402229445385730aea133c15791df1fb608d21dbc1790a8108ae1d987e6840308041158b230a5e178a115c1e3160e04345a288a5114e1a1429581d91b0a0de482384f71f6a186c1db8da305ee2d044fe823b15c5080610081e3160d08060868b450ab62c8c342855f12ea0e4c8238fb50c36368c5a08ae30a56154c45288a70ec20abc66a410d88e22c5c2c48b47021a146429783d5164504362c48b47045604340ec82010a3e2c8c2f1c919099e12fe25f87dc8b13078c29981d908e22c5c6c286ad0bc62d0459d84938d0616647844471892611c45a34493821a14cc7f24471821a3f9428c81d9040108ae2ad855d16462c5c28f83d484031a0481e87f707862022086c201096a2c5c0868b2304561eb45a383d585662cea086c68b0402162c2b985771232133c3ad8201165a08ac2c585890c3e25d40868af502f235b435e422b840216243d68b470c3e147c59185730aee2464818868b165a04344ba8af502f21a92100c2010f5a2d1c28f86391645080630f865b0c86191c3d68b47114a229c81e87f50f7a19f418585e516762d042cc8ac7162e15b42ae83db07c61c4c2388b2309260f54345822b04023f6483b8669217519f63d681e30b91196e30587ad168e15a431c8b230c77147c6884639914e229430f85470aea133c48c88750c8e189c34d85cd02be494a100c61f114a229c2a3861f114a229c2ad8573099e246429191570a6e0f9c4ed815f0402342428946238a3e0aca30fc6050ad2229445381bd0aea188c80f8e9d14ea07744ba83990c3d188e58390990c36187e8a687ad168d186e1ce8af4818303047cd45ff80be27fc11945c9982a28ac4fe8367160d16e65728b6d06c62eba2d8c5b118f6185c63e45b18c1e184463c45af891e18e22d5c69b0a25061e2bd818682030e6404981008b4716646f191e9198d16463078de716a102ee30880ba8a8f478c32545378ac208d226ac5930b7512fe7ef859486830c9c1c483408907094c140447ba292405223bc39b0ad246b2239c263145d10c62ab8acc87f308248b843cd93261c021e2c8050e0204d40c143a58a360f8c71d438587c61f1a1a9c06f069b199c88b434b8936189a182c30512ae0e1c4aa430587220e2c4c6430187320e3454c42e980e228920c5c18b0322070c14b42e185c228cc1ef891085c7017436a42e187c6244216ec5e7189d0b1e139824c85873e9c7c984131d99043e0878e3c855f056434f824704763eec8b983a303c643aa156c55b02720b2c33d84d309aa446c182429d8bfe196c1bf42998c0a228a0c6cd1513a10436086818c80ab015478d424181da08fe02a80a884771a6c123905522e6056433d85110a26463c24b81c901b5085e55a826104b23a6a100c561096a148c2ca8647037a1afa0ffc031003a08ba0fbc4a70c5907be3018fbc836f18141129066836b1814187864a83630fa467941ab938e1c020d1c6530ee1065e0ac852b0296091c1248701032e13641ff8512832f05ec0a9417f8b460ffc2ed417b80b601440b94153806e049c70f414b8656445a08cc38706e903fe30382d681cf0cac380880507760d5c02d891281bb02342498868801b00347808ef5055a3bf2060cdc908263b0a05dc599055d021607e8fec81070c9c1cb8215070a0a446af8197068101a6293878c80cf1834316403f87b646ea009c66f0fd9004630389ea801f13fc62b400d801a3d4c15a8f32801b0ae41588f2e800f11a430390170aae11c2000c001000e004c74280f91dba0b6c16e8ed91dbe003c01f8265001a3b5a007c0070e76004c74280f91dba1b2400082dd1dbe0b6476d82df1dde0b6c76c80c1000e037406480131d0a003c180834d06a63fd40d186e88003001c000873b00223b8c0098e8508f21cc2008c00708ee1cea006c00703ea0954126869d019603240098e85001e336c66c834d00cd000600380cb0192004c742800f19b63364000800d1db2004412a803f069a0d4c1338ed703ea019e08c81ab1dc100fe12a800700263a14128906d1dae099476e8eed01fa17443648ee68023019c0068ed901fe0044769800701ba004c7428063221d0036100800d007e019e00380111da61cec0d98eeb00263a14764841720923b8a01fc0e71dba00447698013199a3a12006c0111da6001c06e80131d0a02ec84f4001800e000407c8edc800301a40098e850002099412f81531dae07d476c4001800e03740098e8500223b4c76f81b10002325476c400180d2004c7428001007e019a000c0111da63b7c0d880131d0a018c00380dd20f601a476f80111da6020c000800d1db6021476b81f702a616bc0a5415380263a1412a825f04963b620a5c00701ba004c03b8e84810b3b7c0098e85001a004476981b1000e03740bd40699dbe01a476c814b02a63b8400780831db607f40428ee5000e032c8ee8ed7001a004476981b101ba004c74280e71dba05ee10b909d1d55054e003873b0026104c742414b80223b4c0d880131d0a039c8888edc823307d41e640e781f2001a034c011046e0d52008c00700263a140088ee30a0a3ba420b873a80cf3b5c0fa82410495004683c80078022046477380071dc6004c74280671da606cc398406782323b9c0038ee300263a142828298802301a476d808b000e3b8c038801101b6004c742806300ce1f440738ed905b6)))) (q (q (ReplayFast.packedGroup 6 0xe6c863811495eb234c3a1c5270e86338206ac0d701aa15f4458475d827a1d7433d82ca945716dc00c802714ea28ac117425784ae32aa166c2cd045d2bbe038806d19a10ede1c683b695d3180c3c14ae386a61af253ac019004e08c2536ca6d04c22ff2498c07100de182c3088e77126109a6037806b04d229d255ac1d70e3d2a3638f806f00d6006401388591866085a45ac71f00de01ac18388b491a7078c38f47d387b61f4a464c0a501fd1d0e09c8742916b088c14048b180e201bc03685e30f2d206609e919910311c7e8ac871f116a22c238fd15911920f8c38f88bc916b22d41c39159151a23243408f3d11a51c7e293871e951b40ac8ac88da8e3f2a344628ab5116a01b4035817303b2046c40f85690ae62084460871f11612ad6546806d00d631fa546d02b22b2370a53ac25d1d4529b60358bfd04b2097474b4a339bde008a092c0d701960492515c6050f0522d606a806f00da451445a49ff8d0637c24f1d08114e20e644b8486f87160e344b148678b623e123f4cf3904c23a9a38ec6790cde19d433d878f0bbd1b5e293850a8c7717d42ef450b827220140f890c10a16032432483a10dae05ca285c13903e21fa433d828d00be0ba416585610d761d6c65c866f20b22014285863b09761c744c688668e3b12ec02f871d10de19e4337867b13c6437c28649e380be1c7443b85db04a633b4467487784e23132437c3bb04f609e42bf48678d76017c11785f510ce0eec062857e90cf0a6c1dc863905a518ee02f88670c7608ba434c1cf0759219e80681df0a1a45fc36d8fee8c7718e431d479387c220aa338c6710d6b32945468ec48ce33b2c7c884091f3918ee18786050bb30aa4169450b865a1fa217ecf851efa17e47ac420f841e278a0a4c6b70c8502c60a480b104e61004043806b1c6a09bc075915d0c0e091689582d0816317640a4807904de0bf42eb82730802091403d80b100d605940b581710f22142c045808d059e003443d887710de0f8c489450b806e036c26d81bd0a2105860448d9e829301ac0b080f30376052400d8e1c82c3058403580f302e2052400d840110d246b20b0c24b003e28aa0a8c4f3057502c61e3805300d602c40b0850b048e09240a480c902a200da285c6ff016219c40b0c05323ea142c283816102b2094c4ff905b0d6a01a2058c05301621e4c12989ff02d6149c649863a8f2702c437f867180a60bf4137806b08020f1c1f885d90bae47d426785271a9a04a4338905b006e022c04382cf001a219a338c009227102c6035805301e6052412191f5078e091c5eb833300561e4c139867101622d8c34f87770da909be028826f145703cc0a44a259f263e7c2028fa6944703441d445fd8c1e17f250bc69f0a263284339867b0f4d0bde17782f715a127f63418685187d1e9e3d38a6c93d704dc14649e1974a283c1b38b66938f14744c049c39e1e2fb2179ca6113da0bcc51649a1837a165234cc69920b126661c6838912f1263611181f092ef318463242fd84ee0bf42e88035049925d60458ffc92af0704392495598360f8c613492f8776077c85a49139f2e3d742fc8f8c92230e244aa435186a2094a479c4d70a2123be10a87f0822f1c9408b80d50aae07948c540fd81fa130a474c3e51e2e2912472c66f0cf21772233c46d19ea119a463ce83135122ee04c910b2279229e26780690a4e1afc09b83c70469229628e88fe9133191c2f5489181e61b5a43fc01b1e4d216e2548afe82bb15dc0ae47e7810e0b3a38fc39d02f2066438f8fb5181a1f9a42bc03300420502012c019004a01ac44c48138a2a466c289481180be17da405d00f12c91fbe10e8225006d037e06f88ba8fbb133c3ee47e79bb2064a3ebcaff12f114a683f87b10a511f4674a8b128f1b29546058361167d1de651183631e151dd62c187ef20711dc625a864a8edf15cc7f2476584ea1d2e89582ce8e9326fc5be474389fe31c239ec66f0a251cee81a88908e6f30246d78b3c8e630e743af429b8cde199c14d472792ee0e241cb89988e2b148456e47138cde0a6e33a867b040506466ca819112dd062e0c5829a832336541c68aee822f045c0c8470987121b8237cc68b0df104de0948137006d10e634588f283cb10e40f245c78d22171a383c47d191916be07e85ae82ff1a6c0bf46ff81ea2f8237ec2ab15d11b262b09130809f424402746c5861e270a35fc52723bd1ab634d89a08d5318148ce42418aaa1d920d2c1a504811a9626791468cfb3834357901700850d76342835c8cdb1a3466f41bf89ae06fa0cdc6051e61042e1c8819a803b00740854193870e064a32dc331210918ee1e3870702e518e607687428c3f44245ca461b80b640ea22cc059079211641f745e38cda3522060c0c11b92103c20584071d75030606085e3082a104476045e39f0e105c75c40c181823e222c4c3e50a3a43ea2afc13900d115063408809209e152c3288ac689ef148445c87b10f661ef43fb8d8f158d06860d0903c88e3127c20f8d2c855f05e44f0410d821a40ac5a382af1add0f56348904e855f0abc591903107850abe778810d1bfa2cea086c10d1666148477842078492081a086c2af021a231c5a342af821a1a5c5a342018d0a1dc2086c52b07aa2c8c0868b450d4208042b488a5114e15cc0f185c915c60abc5a086110c750f560f18ae30d42) (q (ReplayFast.packedGroup 6 0x23ae1c88a8e869f19ec1a7851684cf1adc325413f827e23aa11ac56104ce0b2c11a83e7026d099e2b084d304ce04dc1f4828e90bf0b4442f82d292370e4c182490d8c063f8233bc6a50ced241e88f82ca9203151c7f247dd8d76191233bc3ef0fb9141e33b850723411a9e26886a691d704b401b4333866646ba46dcdf516791a9e34586af20d61a9a46bcfb912e1234e1c983971605100e1d1815508052316195880504d24052460cc0706c62ce245ec10f024e1e0245ac6bb046922c626c87809157183c0fb42ad8a5e0ab23b8c6030ee112fe267855b097d229e29187dc897f246429184be914b15cc47948858c0a0c2c16848818c06327243ec60f052236c206ac60f01a921d62ae8b9290bf015c118444b8d06112a427c05f04cd21263dd842122051e2609c8788908f04e4402483f836200da191c30901b503be16882d501de0c8a007c00f12e920c60078a168f4f003c3d3482f801e27aa410c00f125d207e00788a68c37003c30d47ef801e1fba09bc00f026d207600791e68a8f003c2a347b3801e3f62156c00f0559065e007819682a7003c0a940dd801e0372087c00f021d1ec60078d128f03003c899423b801e08ea3b6c00f1369042600781088103003c0404747801e42d2061c00f01851d0e00791f28e7f003c8e1471f801e26aa2c0c00f0b0106260078188837f003c0df46db801e3bea2dbc00f231516ce00791348b13003c8c04545801e446a285c00f10e913fe007909688cf003c3a34437801e1cfa1a9c00f0db50b36007901e84d3003c2d940db801e036a01bc00f006d099e0078fb284b309ec32341a7841243b20d0c651209d058632b8a4482a30f942c486510ca628ec2b6412ba04e1db2092c74101da119c0538021200101c60388a2e822b1d541a040d78c0e029416a40d58dca151431740cb848e052a038c1510f8901be29387a480db003c8a1406b801e04ec0954027801e029446483110aca069c0b084b1002210dc0cd8031233d009607c8322801f40ac007402388123d1200cc5211045003e46987430046003c00c8521022a22f200cc00f0046147455a868f1f561fd438f802500d612a400c8315060e20bc43e8399238a24a200cc019004e231441f406b801e14743478fab00531ff4255858680331d0c011800f004a1c7c037806d156a0ee41aa80290ca6099c00c402980da01bc1aa84ff0046147403884c50ad2145c26b856b11810066007851d1c09003e01282ed004e1c7c42f8315060e24e4440800f0032396c45583950a561efc0114019804a1c7c013885f062a24e4183801904f60bb455a9015105220c433c890d060241fc3f189310c5d003e012802710be006413d807100da003c13490148033006449580290a322ad434180250e3e009c42f8307110220c41cc83151272078c51940298e3e009c00c885f00d6009418a80d700e2234c07e857e80331c7c038806b0052006406580d50a16234c011852107e246c206ac00f01971c7c0658025004e035c038806b00520064462852b0a4e20fc18a83f101fa19c2065c8d30e86146408a84ff004622f4065868f004a009c38f883f062a068446b40cb8e3e075c1334025804e03540658025217e217c0078ab511a6008c28c849f0b6e161c3d8879f15ea211c40e88a5107e212462990e706a640b2007c8d3001d009606a80250a32032c24f80270e3e2ad40f1812500461d0c2c387b10f661e7c3fb825910be207442388eb1f5509663d8879f0bca0b3441888ab121a24ac0918ff2804b1c7c0eb802501aa234c12c4025819601b401240cb8e3e078c06a80cb04b316dc629871b21cd032e011825901aa127c065892b121a1cf628d8a72819742fc011849f01ae032c26185e50a42161c166c7b30fee1ec43cf90531f56249448386531431096606a849f004e16dc42f88d30046314c87385210e36321c42388490992161c3d8879f1432213a06ac8d30e8601c403580d504b109a633d873c81ab05b406a41a18a4201c4036901b0f0215a4674411580de01b41aa8d3b1161035638f806b00da075c46981730a32008c08a8c8301aa09a40f98aef0ad20682134c06f022a01b413485691242099a134c8b104cf22146bc882084b3320c06041158e3e04540eb8830822b2434038806b00de009c42f8281190603040b68209004e217c06a8123115622d4180885512550356038806b190a3c4c78884091d15009e38f807100d604544698023059a1aec01383bb01aa09a425484a11272240432385610aca155c69e890d190620c4060816d15de32140f981231155035608a82cd0d72234c011849f21ce31542b0891b121a132428d85870f621e7c50c892a804f095440f80270c822a32013c8d3004604541668027094224042ab80d511b5009e38f881f061e0954037806b0032009c1338ea304b208bc74c426784aa01bc00c802704ce09841178f28903f234c011811504aa035c065806f098624e4254881f04c217d47a5481f822a24e446980230952095406580d7098601ac2fa8eca84d309a4037806b1e76098475442cd84aa01bc03582cd10b229b451585f4859b09542db806f00d60064013881f0f0632641668216903f045412a85b700de01ac53a821711b63264571411591a62bd4011811506ca221474381a10ad2207c57791d2822b0d94038806f00da303c0a585e30f32) (ReplayFast.packedGroup 6 0x265c35090ed041207c408d8e870347413c53d81a3013e28220d3c681151a1f644cb88090fee0ddc21f86a10272069c4d38a9b130a2ddc4f08a8116aa027c0858b9f02f2414c7168b8c953743b41048828934f1a041ba842316be35545b341a78272263441481a713c1265e4cb89a6941f2d945af8b6702a22d823ecca8d0d0204c43ec8a9b06ea05dc1b387ed22e20c9410490ed16aa283c4c68a81040a0aee1d982ba95371f64546838714ce0bac1b38a02952b404c5c147d996be1f645b34a8d8d022a3454d89fd06ea108c54a4a9ba0621a848ad89bf1c8a05447234a95937e35547224a8d96be2d9c56a87d912fa0e5c1f091068fb32d940a8903116c11db63fb876c867f15b432b84ea82c3058419f476f8116021c16a41258c060492392c7250fb115ce2b0855e8aa7149c2678536824b14ac2ae84b50ede04947f241118aa615cc08848eb874e010a09dc13b070e23aa545c6a122b61474723428f97ca33bc5f341ef851e07ba544c0c9064127163078a5c83df1a34302898d04460c2c8e081ef026a0b5c18880a89193166c2b690ab06bd04ee09d8aa0836306c40f9403f807e1d42012c02511911b6e30789c48023323c36d801086231814188829b05a127f61c9838f12c920de30788371b723244891862c8aef15dc4e540678952019a4f3c38707222a224dcca9b07162ec24d7c4a9183d265e1c9838712f519b6344866c836319ec0d8434f8cde0d3a0a8c51d02a125861c58a8c8ebb158c3ae41e58aae0792396c0cf0e591b2634089fc89a7134c364433f8d0e0cfa0cbc69b032d054e0a982308edb1a0c404464d8d3e1db2031c06320f5068e32681a286bb0f7c1ae466d93ce19b24abc0e51e0d200607d91da8fbf255c5d447438fbe2b02396c0d30e85180606b86010e591f7e28f8aae8eb71d6c1cc838b132d1d6e54a838d12c1027e04f87df0a32200418287ed0cf61d6c28f89ae9003088c17588290a3e20023efc09f0fbe0c148268a668fbf027c11182eb10521f7c4008f19156926be4d78a9d07162eca4d7c391070e2a2a4d3cb4b071a25f2470c8e1154e0e2c5de48e187220e1c54a47df8fbe2ef41c689a68fbf0e4c1c389968aef26bc09589b8834318143ef409f8342263409a88e10c0e200c0368223013e4704337867b10521dac1ff8af51c2a15dc2ba80da91c3068438981a1044620a48e0867907d61dac337867b131a04d434086e1102a2bd42958af700da0e843f085691ade147c4704af787fe3d4470a85731c31027e303809f231929ce7ca8fa108123b3a4bacf771d6a10247b749098d3619e44ba85b692030aa406b487d8cf219bc33d83d91c021782147c675238106860d085e5051e21f4484880490fb2bdc147c1a10bca2c1c1478fd710fa12d43018917120121f66b7868106ea108c28f8a7310fa2dc2147c139055a14bc2ad801b005e245c1f7828e960f2bd40d085e502721a6c29384cf00de324c3c8882903e621fc11385b705d205fc28690db0b5521f631183e116a22e1a0d0c0cb034100fe01f8818834321f40d0868f209e147c5c441a190fa149c09c879112ce07c41ed8209200e06842908c5a834306843409127174521f6065887c95ef0cac34e824706ae422c1ad497587fe178214ec59b053921f64ba8d6f03c6259c28f868f14e62d3c53e8b8716c20e7443e497592ea2bd68628d6e92eb149c81886d7027207c43c8820907b6401c4ba4aef898611a209fc13f0a8a07c20d8c32d027e06c42db406d8b6e01b2571cf2314d60e4457e4a9196ce0e3c56f47cba1fe1f2a4afc95f132a0e64548495f87160e344af4ab5956a26541c98bb895c32b8472b8b0895c30e1c1c78af6926324c45dc838916052ad61c3838d134529967368ae480db1c7c018806c92cf04e448c48e3844e238a4a8ca6512a20e2c4b34aa9973614745c449a595ba147456c4989872e26224b9c973072e0e3c4d241b7814206da549cd751ad12a1e00f821d2391285e3028a170d891c76333871c9237246c1c88387152524be543892e94f7194c34890d316f2415c5cf495796d20d8c57047db851233e4143411189ae1f6c14b81111d12143a0e0c95703821f663ec81f282770e2c5db406b8276089c10f806a94f315a48c3413ba02a07c409d85b694db29b4578838b14e101ae2db806b03e5299e5338391070e29e2533cb4b071629ea37ecd370dfa3bfc5334a6587320e3453247dd8fba0eec40e864a897f15cc25f4aa5942e0b42490c0ed05a51e9649087a48e37181c38d4aa38a4e08d254bc5b7027e07ca4bac68116ce2e5c4ba85211d222ddc2938c92951f2a3c1c38391152d2a3e554838b177d2a361cc839512cd2a1e1c38391152129d6851900c8e271a34111814d0e264052539c51f170529b61c48395152128ee1dd8a33839e0b32184c30900f60a220adc4db02b5045608a8808898303ec2604155874605520adc69f02b528ae071904a942f3c8416949eb80a605ca448c89102e527768e581b5103a36024dac4b90962036a4d5c0cf01b2079a4bac3910726257a49cc4271f5924c61c3838f15e124be551838b1771246e552838b17750c16182891b071a0e64543492b806a008411749298d1e2902492cb2f06ca29220c3c4d7030d0d561aa839507122772490c4d1031b15540c6435593e20e2c4ec40f181e246120aac15506a9))) (q (ReplayFast.packedGroup 6 0x98410f82270e3d098632481f10497405409a85b6819f02bc01180e709761b5c067821787d619c2067c64904f609d40f8901507d604d443e806c815f008c07386d7042e033c12585ef03e607c4057822904c216da067c023042e039c36b80cf00b6092c09380af04422f5c017826187f6073c39f424b87d6265a067c5f3019e0b8210bc02301ce1a6c10b81f103e6351433c85f50bba23b438e42178dae008c07384bb0bea0fac17080cf1a8a016c1a18127042e100435680e709761a3435885030f62174c17f808b0fd2235210bc5f50ce1033e80a8217065a092a057c0cf04c1008e0738491004602ba151c36903e102be2f587da8047124432482550dae039c25d83af066a18f40f881f3131a089c19783eb015e16dc1ff8671018209c415191d902ce008a31ec6490d1a18f402d8343043e22f231ec69b202a0a24140867b0ba243f2248c49103e61a3407386d70cde19ec2fa82e10f1e2162170c4bb07d60b844278f9089231b5c07384bb026a17d40b686b088d7058c2864369843e0c662f587aa85f717d438e426192560a4a073d02b146a0c3c130869f0772039a130ca35061e0c5425283190dae0da406c82fb0802124424c849707f6094431e81f103e643cc392850b08d617c4445863f0fd209843ad8d6f18b118fe4668a108c7b05b48df85f105850bee1b48a350dae0c640c7857905f5063e72c81f30cf619bc0c745678d361ec42f04369946a0c3c2528a3b077228d217dc5670f060fac31e86708047008c1b482fa8a171b8c17444898372142c28b4319946a0c6434680e30c7e12f48bf84890dae159c392846a946b1a340ef91ed0e0220140d5832b029605640b68a35141e034c26e8ab9048e09c48be4a358d8245fc2874a0f8d3e0d6c0fa8831021e2f5438c82e509bd033e067831e8c7f18fc25d46b18afe1ac4161453d8a7a46c2458c8b1141e10242098f7291633db4756840d1ed104be09788b1006d265e2f8899685870b0c445c88b082a1044765488b9d7e105c7c8445d8c061e0c22e864b06e6191a427c84f094212a451a484f949a128c51841b1911604f40d8475d8ac60fac43f86ab027a1d7442782ca886b12ec21a8e2294a7122c71145638ac615941f5481d903a0eea4afc75b1f8a257a528c83714a5283e75784051d61280e371808d07922a5a4fec43b01b527768cc828c934f30946188c4921ae31a2130cecf04c23d324cbc4bb0ce1260602e83f090d303140b583bb100a21a2377c93d13b91976309867089074054196848286d3098432e8369073e1bbc06f8ef708263be2489c93d0e8d1f6618191a500ed008e01187d88d47292c51e8abb14a1184e89283f085f70da432e87571d1a184c747400581ca0b6c17d874d0dda454c002443f8d46244c204843e919b0b8448948bf891603f23f4c6a304c21fa47a785f91e911f663ec8ea28fef2eac31247d99d3e101475040238046104c2068f428047008c7a347ab84a60a1a371c05d00be07c2351cec71d4e17e4768400181be1b64000453d8f5632d2277cfa309c310347d4443f9f463e642fc8f5e86bf13bc0d8c3e703610c4633c83d8855b2f241488ab084030a4455941a7894230c20cfc7f11881066e342837508460f8c088c56d0cae1eba085c69f0a560564452409f8222066c04f8b6b0346261c1c988d506ce284415681a6813f042c0888b6b0346261c5cc8393033615cc5c3851d06ce284404f83d5174d042e0888b7b0346261c5cc8b6b07261a045d08151170e066c09c819f150601bc5c8837909e22d64085419f96f62e640a88b87027226340cf41a79e3a2e1a0d1c1d902222e648188b870a3a2dac5d0819b0346299c1fc882283470bac0cfc3671421066e0888db483330c44054819a822314f4350868102222d9c4f0809f173e06646d286d283331b8c5b34111833214f40d386810fb243b410491710222067c0928dcb14fa44545c4419f8aba43b41049171220e0f6c3409047181a166c30381f1202a11bc09a8325022e067c0d1820109c21a8c1af41a38fee2d82088c1a70d021f641ba8423087e0d9c29e90ed041245c40cc852b0222411c60691070b3607c480a811b064a068c3518fc909c21fde4c08b4f16fe05e40c947d9833207644cb46e38722280c540453d834e1a847238e450d1e452a21fcb5f016a2d820d3c19912ce39140cc90310fb2441c1ed88a683331b8c34089a70332299c37088090fea152c5078b5b0dc6269c0cc8a670d021b843fa86a116c20d9c3fb8e871f5506664d386e3034e1a044fe843f03322d945cb83670b36441c1008a0d208e138435191d1238106660d386e3134e27f421f86a10a3a080446689e1141e263417591c10fea046c09a898516aa14f40cc85b703ca2e32100d0ed209e082432981f10236080221fc68116c222fc1b38a0906ee263417591c1087e046c09a8981169e06642db81e516fd27f64fe8a0316ca147453d4a03870e0d9c4cb82eb140529ee78c8b6693fb2d841c9836713020bac50449a78dc615cc0d346e38d421b8c7238a8b1e323912371c6a122b6148472281a70dc6441c1ed85528dc7069c3ce86e30f7a2a4437e859b16a228bc1ed82090c021f623fbca09013e434a3ecc9fd15aa0e5c4be41a7951a1a043ec899710121fdc0d389a7141f1a844f08a95013e414c5cf49a7951a069c50783670fb2) (q (ReplayFast.packedGroup 6 0x8e021807300fa013a003d02b000d007601783f100ad001e00387010356008c3b58221003a24f437780910be1007600387010046088400e86070ed61a7c19581ab0d1a1b5c36a80570122264a02bc08700ae27a2048c32b0d1a203c0a94023800e1a7c19581ab100a1c0400e868d0046024405783150df205b40af86d5141e0d6c017827109be14f2057c023000e1a7c19581ab100a1c0400e868d043e1b5c36a879502b20e8c0e080af010e023406480d315dd02be34f87a7021e169c3a2816d21d5015e04680c901a6086c2344023800e1a7c0d587010046015c048c1830295015e19585e5048e02ba011c007065606ac380868d0196060c11785f51fee141c32d4007803a008c003860315d2015c22e83bb0376033404887cf01fa1f7408486470962244c003801d0c062ba402b80cd0fba02442f8805701220eec36b8483019e08240f9832501cd03f625c80ed08d1039e364839b01fa1d0c08b8dcf175a039c8764117a36a08145e340fd8d920a545d680e721da1b4c63740e790de0c044cd40cf800e024402b84830446008c3e7801d077603340dd845d13b626d42344091800e015c04880cd89ba1292048c057004610044104057800e008c00e8315061e129402b87cf012207c40f982f50a16033c234409180ae001c1878315003a008c36b90830122016c06680cf92561c32066c7cf0c2611a2048c007061e420c02b80230f9e129400e90150a1611a40e789b480af001c18784a500461004519400780461b5c00e8007019e015c529809103e207cc104850b054617cc127885911160b82048c0cd0be6039c02d85f70121039e06685f3019e4054196850b026a1c7c1fd8e23012103361b4848280af007400380cf004610041ff80cd03e207cc33d832f0a1616dc2a280570bea388c1ff840108d20b0c27e91d90549033e0458087094a46f406740cd8046100400386d701ce016c2fb8e230686016c06683ff0d1a09a42fa822f03f6140c16140e787fe092a066c68d010a016c1a1821f025e172c2ea8286810b0a242e88280800f008c36b801d117e039c00381f103e6351417a8679065e142c23483cf0f9e151447691cc800f007436b8023117e039c00387cf010a0bd402d80cc81cf006c043808d019b17dc2344085810a17cc80a832d0a1604d438f83fb01fa02460b682c2810b1f3c183908304c2089c2fb8469019a0832003c0230dae0074346869b08020ffc07e808504960bd402d834301221b5400340918686016c17a840101fa1a340ff86130f0211a426b9016810b008c34d86d70d1a021480a82e3043e089c13d83d30585021601183ff11c616da011c01d010a180c64380230776063c3018d3d1faa191a011c01d0dae039c01180850122180c08b81f30cf619bc09684b1031e17c42a3412d89120b3208bc6d7010a00743018c8701ce008c048830f0626016c1048ae90be2346c3098117096226d42d78455147606e40e48dd514e610fc14a8c58822f17c432e40918c06321c80681bb05f6063a042c6d701ce008c04885f30626021402f81170ce1021604281178652063a042c6d701ce008c04885f30626093c08b808510b215fc28c820905c102160f9832d045e17cc186812d010a063a172c68f10550b861728a110d1e3f148278949071a286a096c1f30cf619bc3388b010afe146431082e1025a16c428b868f207a15a43f984c51f6a25dc6308c5e822f0c4c36b80e7004602442f9811707e20d5a08bc24f041217cc1d7892b0556045c42c82e5075a40f43fa87fb0fe61ef435186e51f6a28bc426885114a10eb628f920085cb298451f8a4f14aa16c487a41178be60b9408b435782da14f2189c1f1202a19ec33790fc85f72eac2be42e19f46138476840918dae039c011801d0bd61f6c04881f305c20b960428e5885c317ac08bc16d0afd024619685eb0f5619bc33d88e300da09841118d630bd6082408b8255075e351417080cd010a16bc1d6850d0a320a542d88f4f1ec63c940488f8485c3088c12a83af0bd615fc28c8d450412188484982e1052a16c427742958d1e257c827412d82ae140424e80da81cf1a3400d802f0192034c32484a517fe0a542fa83f10ce1008e34d801d0046180c6438a7501ce07cc80a805b20da04b401881fb0ace177c31b861d1041039e34d867b0cf243f40e7818f03e241b488985e080471a6c073802305ca07cc02d812d03f607d431d42e585f6039e073821f044e04b40f9867905ca02dc6a291ec85cb1a6c13d88770fee0eea096c68d068622f2073c69b03e2405433d90fc819f129430389e880470bec80a401da056008c38080cf003a264c07384bb00461c0440281ab019e0074096832b0d1a052c17284fb0ba21ac2096c32b0d3e1a3438c84cf025a400c30d8bd710fe17d41728ff70a0a0b0a00ec32b0d3e1a3438c81ab0e021dac10f80cb17ae2d8c01584db003a0f4c6ab40cf80461a7c19581ab01ce12ec34686d70e2219c407385f500461a7c19581ab01ce12ec34680cb0bd61b5c3888670815f233c1ab4023a056039c25d8023015e192418980cf08d61b5c130821f044e09ec2e986b107a71a3428183d30e3d174e2db83fb0923073c06d42618bd60982235c0e709761b5c10b80cf01ce17aa17fc46b0a2d0b867538ea51d26024475a4261a02a0a141968252819f02bc32480cf07fe) (ReplayFast.packedGroup 6 0x1c648b8827b04fa0d0c7b28ead1a0a3c3202bc1ef008a039c40c83e322e2082402b8a2f033d019e02281ff01f9015e3de87e307c6015c5c4819f00ce2e120ffc1ef086a070600383a7038107be0228035019a07b40738007037e0f6c06341bf800e01140668dbf006a07b40738819037e0f8c06341ed84462402063cdbf0d062d5c0638c890846072c3418375226e23820e5ca8f06e9039e04a80e702fd04ee2d687ec81cf0ffc0228095004200cc017856704e245c2066c13b01ce0f1c0e580451032001c05b83d1006a025406682eb009f0e9c1538f6f1f0a0bf402783e31bbd033600382eb019904ee1ff80e6819b04fc2ac81bf1b7e04fc0668297151e04ec2b4877c8397039c1ff902b0bd5063e54788e10c1a246a09fc0c7019a0e2c1c88a8f027623840c7844d1769039e0228007074e039c02181cb0d1a04fa0e5c0e7008a03f607e87ec827f158c1f5813d131a450207ec67b0621039e04a83d701ce04fc02283c91032001c34681ed05d612ec1d3860901fa01b420f85191896072a0f6c04505d612ec1e481ed008a053406041ed81ce182425d809507ae04fc02283c91032107c00383a70d1a146462581cb0383070445840e7808a0f241eb8095000e068c8c983a70976039c2d88f791f0610147b840fd9eee03f47c041cb9b7e06fc06380cd07c60e2c1c8813b0a7e2ed20e0c045029b09f48b8413f8bce1a52073cd010d3621dc8b84095808a001c04a806b005a006c01581a30382296446f4095812a12641ff8626816f02341e7806a812b001c1d38045016e039c0218881012904c61ba87c70f5e108c4684095812a29643104095800e0e9c0738043008a02dc2b2819504aa2e4c64e81a3054218843959193064204fc232845f175e1fb409891710cf619bc33c832f22f2459c24d90bd04fa2e742548f571ece3c1475882b1012904fe02287ed026219ec33c90b907b201aa073c0b7008a38040738c8b0cd23dea073c045011a01ac01a82a91c02053400381a3079220641d3868d23261fb48b88675064a1b2407381ff027e06ae1f18f6e816f011405b81ab0027004c7bd41c1a012189a0d5c0b70356011447187ed0cf619e4196832f0a620fac1ec90090c4902de0038045035602dc0d19193074e001c0d1917100861a3409f81cb1032055c7b7413f8c6607042b186bc816f01148b880b709761d7409f40b78a3201148b882eb0fda072c05b8620839740c41f540b7800e206405b41ab808a1fb433781ab205214b40d5c04522e2023403583c9092a06ac2dd813e83571464003804522e20824046806b0792206424a83a7035605c42dd88b0838318d413e88b0835736fc8c981bf03330f8c17240b78976066405b8216833308241d3827d116236fc53381aa82a71a0c0a9418f93ce26e209fc0c104fa01b2096cc371b9d01f61c9896280db28940368f9108163e2a036c411080e3e72022c12d0446011423d852d008901563078c48808b04b403691c10cea21d4036812d03de04b44c6811b044620a400383a707d6063c04f8157008a17ac2d886211f2d01168e0832d0cde19d433d898d0446238c34683350b6a01540228f3480ab015403e4045855609540e582a91e063d5402281ed04321ca41be90b70dd624d406f8f3f0dfe3ab202ac0eb00aa0214458406d825a4704196806d05520532036c12d238219d409f80071726238c303880300da0cb41118829131a046c1d3818f013e06642318f3083330cb433c867b044606640e0821b8bd6219a0e0c607100619e433d822307fe05fc48483d908b61d920ccc6070c420aa416a845b0c4a0ff41ec418f9b7e464c0df81c107c613b43d1844508461ff47d586510ad904fe096822310524704196898d000e0e9c471809f0332464c1f584bb027e055e0c1818f187d04fe7b6816d134d04b6096813f02ae14cc850413f825a259c10d87ad027d067e0cf8c44827f001c04f83050d9204fa10dc12d0436055e003809f025a2e944b386c9060a20243d0854b013e464c0ab820921da2eb20abc6c903e2405408d832502ae039a10dc533068d07fe04f8ba4827f16c48c990471f6a22bc09f41c1a326147c0dfcb61073a2d3a0d5cd6f0306401a0abc3e3067d054e3428dc7055a30f2096d02b025904fe04f8ba8825b001c09f8209060a04b45d690ed174904b6003812d02a504fe80a832503e2046c003812d060a1b240ab919301ce2eb409f8e870709063e1ef83e31855060e1f083e31839055e0038153860a3a1c6b7413f97b2081456240e781ce2aca096c007027220a40f9821f044e19ec337832f20b2287409f81530a4e01a44ee86bb05d2144c28681571a46444c09682590c8504b6096813903e60cbc33c866f0cf620a4113821f000e0e9c8c98a1d027e054c29389dd14060ba41538bad0a2614340ab911310ee0bf20a9c4d30aaa062c21d8d64825b001c04f40b784de02da08bc399072226a207ec4051edd039e62382051795033e04f9192819b36fc5ab90050b3215b46ac83e316e1032e7bf8eb3081a3dd2057c683224d02460c389fd037d01f610182ce800f001c0b5886903e101ce0b281710a25015e1f18b80800f075c003404f987a0f7c614400783c6001a011c523114e0f1c33b4007800e19d480a81f30d5e19a4339802305ea0eec0dd816d02be43aa011c6af0cd219cc011901721f9))))) (q (q (q (ReplayFast.packedGroup 6 0x10943fa85490f7a35bc0b081e3075e06c4111c6050d5209640d2813e8363004c12a82e3036107be58882990f522c3a0b0c16103c61a84096816105e6078c0f78d6f072e26b481e883505c907be0b082f303c6004c5978b3d16262c7c113903c82c3088c12a81e3075e05841ab81e302c21a041ba8377088a07bc21181e302c2088c12a83af056614842118d5518710ace28e83e5148a09b432b890a83df147c2908c1882c3088c0f182f3002609541d781ef1ade0e5c13682ab0d1e40f43fd87f30dca3ed40b089b1104e209441b857682c31ff425587f502c2230c4dd41ef9ade0e5c1ca81ef05662562179c2fd065e0bcc0f186a1065e0d1e0968d6e865f078c17e8255075e0cbc1a38357872e1484136434783c614641a1832d02b20d1c35480eb034a05ca1a3c6a10d021d0c1ba82150846401c3ff83e112a90d0e0f190c4865f078c17e8255075e35bc1c4839704da26440a8898e85fb078c00986a1218e088c5978b13207a00a625080288447078c00986a1218e088c81e42fb80261a3c17d42238d021fd417e822285f71a047d587f50446409c17d432d862a17948574321872e2502189d07d15bd056e1798d72812300bc04840338066056a188c0131325081e2d2820680130ea406c83a7048e189c004827304ea02e2186c8770be90c161878a1686031de44e141b1836209b217ec6810fea0bec0a881910ed90bee4b591b915d50bde1cb838912850bd62fa800c82c31ef40b042f3872e0e244ca41f18d5206940f842eb8f7a0ba66aa810c85cb27044e688ab13950b8e6ac82d485c32c541f28b2085ab148445c84a107c235542b5844f086610620b0c3e502c10b3e4fd839513c90b2e35f85d1222d0ab628f83df055902865f98b2080c3028403042bf857e0d9c41e42bf911a0d9442242bd899e149c41742b18ab623ea156c6810dc21fd486c8faa854f147c4cf42a58d4245ea151c1590a5605ca126d17320ba0932150c6bf05263a243d2429792a225841cb8910840f0cc4103412f825e00dc33d83ff0a2d0a5647d85550527133c293869f02b243aa134d1ef05010986340892884b318e416b424b95ae092c56e424fa1922b62125c68f1f5620d4455418383060afa113c7fd09561474461422392da46e4576421f872e0e244bd421b872e0e544a94219961a33bc5874217a42228320ffc71506ca07fa100c52114fd07fe2908a0c83df07bc1cb839512b507be535839912d906ae0d5896a83db148459a41cb8a4206c44ae839512dd06c61cc81b08387148459841c18a422ca20dfc521173106c61cb8a6e83570e641cb8a6881bf12cc06f41a38386036a0cfc0f3182503be48a80ee831f001c009882902a60c1478e418384c60af203fc1a900fd054e504836716c104ee09d82f2829b004c1e6413f8a4e1e4209dc2f7182e0bdc09d4135824e04d401b413d909228ba09dc2f1155504ce1c6897e816f17ec2a34095816e26a41c68bc08027025400941178e862acc0cd8ac481cf128c4d740cd8d06186201fc03f18e5031e5679107158902de1c98387133502ae7d587f50f7a15bc7e287ff185901f600d807c812b001c438879480fb00bc1f8846e80d708dc2cc85c480cf41cc3d24057a072185c8e78814809f045c555811700f901165e5838717ed010e1d3919312e900fe5ec82911589004e00981d90089004e0228007007e01ac00d809511ea1aec0d188030aca1564099808d005a0fb402180570026296409f804e80af011401f806b000e04cc47a85590aca1aec401801b0346010c06980c9097a0fb42f485e7027e0a4c0e04043926e247448189230852243a01fc0570e26001c02280570026025402181a3232600bc1d3806707b60f1c1e5813b007e1b245d280c71f0900fe2b183db027a0b2c1af81f301560c940ba803f1f09019e01a82a7000e068c1d388190026464c5d2815302fe06ac0c1404380ae025400383a7008a1a342f485e500ce0bac0d180cd0aca02dc1ed81b107920f1c3648ba500861acc0a680e7018f031c5d440b780ae033430180450aca00d41758007012a0a9c0d180670bd217941d3868d10322e940a9818307c638243598d2d079e3da445880b70b8209dc79f4183988e185c62141539ee23d6c1f180fc819b011402b82eb000e02540d180670bd217941d3868d019a0f6c1e483c707d6158c021813d0ea21acc0f980ab04fa0c940ba80e7007f00fc637861718e500fe5ef803f016e1eec1c0861711c1039e7bc8f83081a3ada066c1a3074e20643648ba503063dc405b80c79912185c21188e106e902de48d910718f1019e00385e9019d015e01a8095000e011406680e703da015c05b83db018e054c0c7806682a70e9c7c240b7812a011402b80e7037e02da033c067174502de00383a70346086c7db87ec80af0334022803503da358c00383a703de015c0d88153016e02540668045006a07b402b80e7078e06c41ed81ef1ac6001c1d3818f1ef245c4104827d0ade3adc21187bd0fc60e9c0cf418f831e0fe4803419f82a6103431681ca81fb311c1008bca80af011440c81ef019a00d40f68d63000e0e9c0a98057016f24bc5d18b9706ea1b94254862d00cf183c5d0405780ce011405b8095019a00d40f680e70bd607bc6b18447000e0ef41d380571ee23d547b585f9090210bc3c586ed07ee19f434682550d2e) (q (ReplayFast.packedGroup 6 0x1a0c6b78375155203540e541ed8d1e44540e5cb991a1e2e1a0e1c2971add06ae25a8e6f121903c610f80f0830b262457240198032027a054c1ab17ca0f8c1474019800e070c0c280a9012608245ba897f072e00620e1c0a903c626fa0c2cad7015302a41d7809e8153027c05480930412061404982090d1e04347e290ed03c608dc0ff868f04123f1451787bd0fc61eec7da84210402070c4e281cb044607b211bc68f0126082458e8fc48447179437742019e821b1c20f84270ad2090456d4185872e31da05acb3102a22c82054c093041202d41b2897d03c602a413640b5812608244b481e312de02a634783e10a4220aa049c093015202d45f48185002634ba0c2c093015202d43e8418391a60e3c4b840b5830602d41b180a9030a02d43408971165e12842908afe830b06140548093004639120f8c60b0b7d061605a80a906c625c458f8393055902d60c28013016a02a404986a10f1227820e0c243222d061604980a91346234c05a86811c8a1ddc2b480231802410c85640b5812602a435080b500261c044f040b5812602a44d188d3055a2fc2054c0a90e02024c5498183016a061405481c10126149c3bb88950ef208ec0de82948383024c0c2818e8243184413083b3024106160548023012602d40c281ab06c6147c58641ab8a3e2f920c2c093016a02a4085818506c62c346dd8b0e830b26745f28afb17ce048c70840b581521c040d580b50152024c1b38363031e1afc3bb83f70ad235bc0c28681229a1b841cd839d0f9245cc11b82470b8e2bca0d5c0a9016a024c35081ab0eee15a48a6839b22e607c40e08a2683e31afc1fb86810dc21f2411b85c7048e070460141ab812602d40c7c2a51add02d605a81838e0202a205ac0a90046024c34088090a96060c35089f5016a17220c1c093015235bc28c81830152024c6b7851902b2063c0f0867b0fc205748e385750301008e01186be831f21c43c34183848e05867e7867b02ba04ce1d4917281cf14d428a40a9813e024e09981610e02056c09980e702c2078c0c780930e020d9458982011679024e0b087010266063c0548365162625c453880930d022bc41bc84f303060a44086418f81ce04cc0f18ff9149105860738133000e0c4a099c0e702c204cc380818f03560d944b5838d15d506ae4f983971289063e0b081330e02063c0f181ab04461c9c25381f104961f8c3f287eb0f7a15242a684ab05a9092e39388ab078507c634790a90c2207c2113c96d071a2bb2111c7010321063e0d581330e02058407381e3031e088c1cb8339129a129c3a9894a84471c0449f838d13e106ae099870102c202a414b418f93f20e5c4a3413382c2063c0998b4c831f001c0c780e703c6085c5328151094e06ac1b28ad9021a092c22685910a321f4c56d41f1836a1f920d5c0e702c20c844f7418f81ce063c11181aa831f07c40c7422382c2039c0f1821702a2089c1b28ad912ca0e64531830f0445089e0f180e7042e0584190893f15b20e644ec8d8105320e6c4fb81ff1cd1080635086810bea12ec25187b904c63cda0e0c5210a81058635081c106ca058438081e31ade14640e782a1218d07f6876810c8383039c0f181610e0207f47fc81c083fb3fe40fe82ab03c6039c10081610e020ebc34089f91ade20242a587a1056628e434086e10fc620242a68a4d0d421afc2fa84bb07ee213c1f08a5d08361ee479b861512ad08060fe80a98d8a1aa40ef8d7f015107f60b081e301ce1c047fc820f21da292a0e0cb1106ca28c20dac5990a96153c58287fe83572b5c1b28a0682c3039c0f1800703fe35ba078cad3071a2592075c11b027d039e0d5801301ce03c40758b13072e26b2078c1e3002606ac29089c1072e2cba075c1ab0026039c4f182ab04aa078c1d7903d0ff61fcc3728fb501d603c444f8b3d113a089a078c39705c903ae0d5801301ce278c0fe816081cf070407580e71add03ae07583070382078c2f286050d5203c40da40eb83821a3c075904f01cf148428c81e3035605843408c5b01ce2e5c3dc82470eee1afc176826900ce125c69c40eb8382078c18a85e5065a35bc144828301d60be4006820083fb149c0fe41c183c606ac0b08d6f0a4207bc5cb41ab835614840f181c102c20adc611825916e90ade15b81e304aa0ebc1368397038206ac28c81610d021b843f182eb05d227145cc42eb8a322e6c174c1cf05410b8e1838289050603ac3a542b7838206ac290801303c62c4459a810d0b36183c29c425991fa1ddc35f856907ee125c0ef85a301b6100c61041c1835614640e081fd8d5203ac36283151b021bbc14081a50bca07f41a88172838306ac00981e3039606ac29081c102c2078c5ba832d03dd07060d58521038107be0e782948383078c0e08a7f065a124c55f41c18d020dd421182b70026078c0e081ef162107060d5801303c60584086910707b614640e084cf1169070634780130d024034451839b1cfe07020f7c0130d020dd421182e8836340f43fe84ab118506ae6b781ab072e0e244c781e304aa0ebc6b781ab072e09b481e87fd09561fec21287f50a921ef417141aba07a1fcc7da87fb0dca35bc0098255075e06c40f781ab111e224c58c82ab044f20dc08641efa07a1fd400982ea836340f43fe84ab1ade058400981e3036207bc0d541b1862a40f43fe84ab0ff6) (ReplayFast.packedGroup 6 0x156c054c64d0492207a030c0270d42289c00780090a4201844fa8abb0f3901863508a270a420afc34584cf0a4e1ddc73985690cb613dc5518300804f002434e82470666003c356917314461fbc0c74009801e002429580a9057e076c013860503b2018404940b582a227d2054c009021614ac0ac869f001e078401386050dea0c2c32287710c96123c409917720c20d4c7f186670f0d009e00481d900120ac405480b50d2202dc82987f50f7a009a05bc2a713fd02d64b980a10a3e066a054c68307c6267c0508bf51ade1844208888880c302dc7f24027991225cc82740098d4205848188009144e01844fa8607014a1474054903d0fea1d9c3de879f0cae0f8c2b88dc50412046c01340a982c240c40048061014a159430389f5057e065400782ab015203540ed817107ba319c1f186b51a523afc1b383650a4a2c22054c60701ae03bc14c400982c20024048c87101e21e1a004c161206200240db82a50616003c3478fab0fea1e7c0c88209061202d414180a9048602440c4400984aa058481881590d3e003c15580bf088e029415280f1222e0d64004874f1ce2340c0b880df199d03c633a86670e9d02fe0b09031054a1a3c7d587f50f7a02fc34186e1156e0ce4078418fa22e093c14241618d42063c0cb81c502c1065e15f80610126149c0ed418f832e00b400d802b005e2a4c5eb86bf031d07561f18e36832f092c1528197038b158447d41978126087440f855502571ddc0de8292817f15bc3ff80bf05c204ac5f941919f561fd43de87ff0f2602fe5f58b14801f02fc007870106221e540cb81e31445003e05f81e3001e1a8415f81b102c327d4347914b0b9105463118300817f02fc19590150442201402d800f0d3e1e1c0a581c5000e288c087918905fd02fe007815102c2181435081b1017e07b40c886a113ea0a941f1868f03aa17220f6c6a10be1076e0ac80d502f6162441641b182b2149c35f85f105960ffc1988589057a04dc4f54191861e073c0ef89b52276036a05fc00f02a201840eb8093017e05720b0c93d057d05760ef830482a3003c35085f4821300b400d823080c31a841808a2702a227d2007c06102120c2c2f286050d4214ac01981e103b20ac4097809305a23efc0d58fe502ba003a097c60500260894138827d222e0a8c1308140821301840f186a10bd60184044c2470a560582030c061011236041d1893d01bb18140ac81df01b603744da8bc31fde0424889879904ba178a06ec1df03ae18141838a8704b1022603086a10bd6091c183869f02b2073c8b9911706663eec33586750cce0cc404d80890c0e007406e820305a103762f582250fde04bc1ff830d22260d4c0ed81e481131a842f58307039e026c0ac8fbb0d3e004c06e80890116021c04681ed237a274410490eb03ae146441181910e4e0bec1cb83890362263a06ec6a10bd6073c04d83eb03ae091c88b83310cce19d40ac866b0d3e0ccc04982250fde04bc1ff81df01ba3d42061c1df0432144a04dc6bf0eee0a4c0ef84010aaa030a030c0610c0e026c185828f04e20912147c06101360c2c303828f05a20a6614d9116851f09c4134c87122e5026e0ac801301360a9403086a10bd6091c7fb86750cce1d3c12542198802036a04dc0610c0e15842a986bf0eee23ec1f383e90ba234ac2f289e90b1101860098299054a0a3c03086050bca0c2c3478fab0fea1e7c15082d705a2026c05a80a90ab2061c566857909fd02a613480a906c6086205ac013054a1a3c7d587f50f7a413c3c983391ab202d2150c013054a3eac3fa879f0f7a08243c982690ae2195c2cc84e7183509a613483e31e3d01860ac829907d60a3c34f86a10bd6091c7fb9173066619ac33a866706620a8413d827f00c20ea48c480d1025d0a8635085eb048e05647fb83310cce19d4335869f066645cc8c782a1050207b403c8589025e0ffc1a985e085431a842f582471fee0cc433386750cd6004c14c82a50d3e082411282b3054222542c4812f07fe0d4c18642a187c220ac2b786510f86110415042b395c2208a150c4a30a72106430583f71ced0a66818828f80261a840498209043a09ec138827d051e2a4c1528822851f056429391730d7e1ddc0b980671a7a17ec50e8137103e0ffc35d889884d30f8c1f08be484c319d433390ba84bb09c489586c484b30c1c30281df05522a9200ec01b0039093e03c858884972a4c6b742418d5e1a2c26881e50cb604dc41f4237875246a210fc89b0a3a225a090cb2516422bf43088121076a0ec4317901d1b4503c659280f11641086e7e2810c84031e7c3de87ff0aa2471432b8397067613a44db41ed81161f9a0dfd031003106160eb801881e340f43fd86e508561fd43de868f0b3232248548611080a170a05ec0bd1c85035601a8e4a8033027c00381e3003203542b0868f0d0603c44049047209e152c28c8715037e1a0c87683371191035600380d50d1e093c8a5818481ab0d0c0f180d503c60064301903d0ffa12ac009868f03da36041cd90690c163fbc24f85870322413a0f6c6830401072e12e87f8830b399408640d58026035455489a5030a072c1cb89c713050616347821b03da29f46878a7e81ab004c34780190d0640f4100904f0ff6181c0c280d5021a0e5c4c3420180261a3c81e904f0fea086c4b28a9f14c5072e00c86070d1e))) (q (ReplayFast.packedGroup 6 0x23a45f6400f801e067c1f189fe833f003c1f18009000a3fac0cb801318c6038c5a14197848e09a202bc5e50a85003e0068009000a3fac61d819702ae180c007830b031e310c0c88057188d003e7f5919100262c9c0ac8ab3001e085462181910ffe1a4c3734197801200340028feb220e311a0c8c5690ad610c461a418f8616091c2f2864d044a0a0a007cfeb048e17947e3866b22aa311c5e5919101fa0c94305829c800b0034004800f000a004c81583e301690016815800482830854057409389520412002c005001e0034004809307c605020bdc6930c220dd41158a408283002461d8c43022312a434181058c222222002c2dd048e003c002800d00121a0c88b80930cea199c082823b0e9e14641f18bf7028230ea082c09307c61a0c5fb8c3b0f822aca049c3e31891003e815800e808b1a0c40487a106ea108c2b686571431003e00680130012003c04980b5008a02ae59b838f1809003e006801300120414088800f015627fc63140ab8a3602aa007c0091876003c6214111820a0014006800902f61a0c1ba84230222146411d417b848e004c3418bf7164e30ec2548fb11566445c11d80f10a32050642d89bc81c7146c0714105801231a40068c490a36004c5a480e38d061f1c19e813081c330441c78b42816b2fdc1c78b268127305c1c78b48808b12a439e4005a05612ec00683eb01260aac00982550012055c06380e10b6a091c7a280b515c201140028bef071e431a002c79b0efe1f8c20e8631076a001205ac00d0012055c1f584bb018e038405a900681c317ac7c840b5801200340ab83eb0976031c3419047181a024c15582550b6a091c11d8f450a3207ac0ac9173047a3c541cd872f0e660df4805839f213604141b687c70ebe2f2a055c68306ea202421187a11912310c71d8b4281270024049823b0d3e40a406b4093801a0024009852d02ae422405a400d801a024c011800c812714bc0308234801b003405581ee801b024c0e28093001a03841858605052a038c0e3864681c30024049869901af188425d85eb0b623ea4063cc25034e31a2006c00d0126071205ad107016a031a006c69900190286341837508461ffc05c8b42801b40c4004801301c2024c046800d0d060dd4211808d0ffe02841f08aac81770f6c09f408d8d0602346f88aca814308542d48ac71635024e293823a811b1a0c8318df11685003e25480ba801b0f846174009801e0324043801b011600b400486a1001a08bc0508701057e02340ee8093122e0c7c17a40a18012003c00d802d001a08bc380817b0f6a35bc06b821e811b20e41b28864801b00340f180a0801b0284004800f003600b4009823301a60344064808d010e00bc015808b0d4205ec0c7851903ae050404991eb0e860fc423484c3062a0cb40068277017d063e007800900261ed46b740a18012003c00d802d002608cc050818f10d6147c436801b005a08cc043808b03b2024c48b8a890a563bca0c7c1d9012602240e240a1802602840bdc00f024f2364068829282430854831911d017102d6831810c801f003c003800f03c605ec05a812100121a840938297218e035e1b280d7067a43b480384e51479062610a80b882f71a840908127218e003c0938519001202d4090817b0302046c14b86a1017208543a1418180c2056434f91eb00f2073c0a88fbb21d505ee28c81618d3e056447981df0af215ec06d4127816a00240e141218012016a06bc36506aa02e410782150a3a277a05cc6830cb102d60eb800f8012003c054c14b0147004c1e2400f8012016c00789f50152038478e400f816a002402d8683015203840518089024a0dd406b84230172147c0078afc81af35bc1b1851f024102e66b78dfd15c502d6004805b0d4202d4004815900c202a40708093041208cc411851902f502a60ec80a38012016c050c2a500121bf46b740618662070202dc05b038a2a8c1988249222d016e81888470d3e008c04986a70255003e05090f11539002600480070012003c013ca230f29003e0048805001e1c04110812700b60cac34683110296043c3c0826f01710076045808705a5002600481e30012075c0308009001e007404986070ede009c051878722e6073c39f84010b5a126c1a740a38126424c013c6070ede0b5c16880a32256193200ec01d001e018405481591aa234d444885190412208c01383c31e32089a054c0370126181c2a985610ede0fa405440378d7e0ffc29381591aa204240bd803704921932030c00903ae018400e8093049a424c30382d1122a0a62030c0d7003a002410481610a32075c03041618212076a06bc01d20621afc3bb81c516c60354049402786ca0bda00ec00f00121bbc1838027003a1a7412390af0666089435691172012189447240ab839e026a00ec00902b2003c0f78307004e073c37780ab0c0e007406b83090512036c03c8bc302e2054634f803321d6136401b40d78156002400781ef060e009c0e7820901ae0184077c2a91085018634780608157002400781ef0156075c17140ab8d1e073c10480ab01af056428c803303be02fc137817303ae34d205fc159222e178c3f091c716c60fec0c040619f561fd4100821a804f090c10e82828013003c0048027057e0564030852b016e27d428f83e31ce23e4c05f898100ba00d41ff8830817f067c0b940b78d4a) (q (ReplayFast.packedGroup 6 0x17d40238067828245d2023c02520560014023830109460f842c885c8808f02dc0e24031801200148158037008e231c70d8067001200148158037008e386c012855b0a5e048200fc52f0c0612d411a8fe503c2151c00f80310be2029c120874080cf019c8ba403783c600960468037000a40ac012807100121a0c57c802b206217242cd90ed220e411c10483db015e06b2046c005205600dc00480251616386c500868315f20e742e490ed04c61982012c071006e0094002902b0b92166c00486831ca640c4047916b011a04c4876904707b60c0410480af88421802047c11114590096002902b006e00244638e1b004a01c430286830b9243b41bc820904260cf419b84f109ea28b4510819d20463eba038c005205600dc004808f140229dc1088b0b05de2be4038810c811f00dc002902b0012011c7b085c8808f27b41b08aaa806f00948158005001200dc02381d70156043487682090d8a0a6c8959116808f280453b8211014207f201bc1d7004a40ac0028009006e0c3c30280ab210e023c0578117042643b45f189d5008e0d04391819c815f06c437740678246062201bc0370097066c8a890ed0172011e08f89d4806f066c0aa4025a056001400480251692280401b9031164e2cdc86380be806f0024012902b16922cdc055800514021a0c3df826303f90096815804b000a00dc023800900ce394c01290ed0b9100967298209042628fc046802507ca0c02033d031006d012e0eb8037809600dc002902b144e002470d8683015e0dd4404821308461e8407e4037800a40ac02580091c9e0024002902b118e40ac0048e1b0d060de427a8037042602ea01bd02b000a00245168a21025e0c9c7d7819314b60a2c0bc81b10a4e291c01b8067040e08d2025d02b0012012c34180ab10121e841ba8423027627241d289bc827740ac004868301560dd421181170426356c05c811f8246311a08bd02b00121a0c05588090f420dd42118005149e03f61d28a3e809740ac004804b015602ea025d02b075e00140048213067229841b78759178a1a0c1ba843d0dc21f8c10981cf052614d452f86db220d011e815800900962d2407e81952056002453b80051402038c05082110d0647141ba900702ee011a07ed02b0012012c0028a0114ee08444bc8d3303f9012e8158009000a08b48a8804b027502be05c8d7b22d60d84091894e80970584815800901fa0284004902b075e00148a88117238a43b40ca868301720dd40579007009605dc2ce859f0b32047c63e80478fc61ce417890cd0c620b0402384130dee07a4135411f86de21744308a3f0eb2047c00b4117a056002408b40fd82c2002481583af000a03f20cdcd33211904760918a3e81fb454434180a101720474876837502ee06446d590cd1b1203f20c8cab30246258a0b0d02b0012001411681611692280453b82f1042206440c0c31d03010646004902b000a05845008b49075e0dac3ab80e3216e40c453b821105e21a0c4bc8d33153e401c3dc8fc30e72104c5e6826a82770c7409d81818bea3cca0b0c009205602840028155a2a202ee05c9007023602ea08ed15106de217443089ed129e1d6483180b9015e012c08e859d0b3e005a0a8c395031104ce2b583b682630f94046412f8d060382088c21321d9038e3498611036a1f943178263039503861c7817a81871ebc32b844a817f0f8c55d84a90efe149420e406b8d0604c2022c4cf0cb6207a017c68307c604c2015c38707122c2a006c6c307de0a32002c00d01c200340098005001240ac47c838f1159003600681e3205600140048045000a003406880130012296445689230136243c1f180e2801b0034002808901a200bc015801b005a14ac0ac8bd7046e471a006d02b000a00240068045805e00ac00d802d17ae1afc061890e801b091c0688132800b00140f18005001a1d84009800903b2386a006c00503c60032019c52b0066018418586050ee20aa409782d0801b00240068005008a044403580bf0ec218143418bf718862f2c1ce86930926307452181aa80d70114088806b0012001405fc76100260f8c3418df1011a2d0a035c0050ec217ac006800917ee310c6248bcb073a1a4c308915f0fe2205c104852b0a9e0c240e8806b017d05061f1808d8d06401c404833d0a961e8419f404580120034002804501121d840928157011904960ec8124811b1d84009808c816b16640a04045800a1d840098009016a2c2c5a48a7715f20e740448b430c221a4c02240b5801200143b0800d0026044405a8bf7188631245598bcb073a23ba088c0890009011652b90e0800b001402280e1a056002400981d70157266457c8397133502860508a7707162be2050c39507122a62022c009000a00340228feb00c2028405580c387c61a0c6f8819b0a36318a05ac3e3011902ae03080a11fd6073c3418c4318761a4c2498c1d0c0606444da81f11fdd028618a801304460cb402b8079046501160048005001a004c815815900c201142f580ab0336146486381610302046c0508209042a1d0c18381cf051201e40a840ab988631240888c3a808b0014004902b02b21a7c00682471f760554061851903361a0c6248def1875003e1f18044800b002400980051fd6003c055800d016a386c8448197012203840cf90c7163635648479160833f166419d838f17de) (ReplayFast.packedGroup 6 0x1b8463a87e3006e3792011c005003e00a40118024805324948158c5c804b0014815812d000a00240ad8d6f18a22f644e78c3f099204ca011c1cf0525007e01181d9003e008c7f58005005200b4025808905623c74012402d83c6008a014c01f1fd6008c00d8e61000a2cfc4e7839703c6042c0448c5118de0ac4019808c8047011c011801f003600140168d99031e024429088c10fa200a48294047805a008c002801b003e063c4608d990a42414c3fe84ab008e45843e84047800a007c7f5802d0046006c0c788c11b32148482987fd0956056434f81c5004a01442ab8ac90ad2160a016c01b003e1bbc6c081bb01b9008e0168195003e3fac00d800518ba398459f81d71816008c1c780910a3630ac2508c7308520d748198c51083e29e2016c01f1fd6001462e89cf008e2cfc7308e1b00ae30ac02d8025025a055c016405b9fd6001461584a1011d015e002801f1fd6006c0c78c6f18ba2cfc0e28025025a048c02b8c510aae2b3463985690ee9015e03887a8808f006c00f8feb000a36041d18c5d167e018402d812d008e0aa40ae401f80ae007c03381dd0f5a00146058e610e6e2cfc044838f0125019e053805780ae007c3d6800511b614ac04480611182019c01286110a3e389c23b8d10814f007c3d680571c3600146058e610e6e0224049c17b18dd015e0f1801f80ae007c00286a1012640c405387d1004a24c415640a783ae024e00f8005012636640258ff88127007c00286a100b6024a02bc0611546007c350801b000a04b405380a911b6366425480051b3215940ac901901e215a42b58fc7159a015a054c0a50c0e0c1c84340a7800a007c0308aa30d42024e096815b1add00b639d9160803f00b400f902b000a1cdc62e8c2b094e001459f8c0b071e30ac730808f0a520092047c7770ad2161200fc02d2056001400f801b18ba2cfc605838f02b2398439b80f11f8e024c637401f800a00b481580611546398439b8c5d025a12a400f4071a06a23fa025c8d30306268a016c005005a40ac59f8c2b00b6012c61f8c5d072e14a202dc1cf00b500b6002801b060e40ac62e8b3f005a073c030812d01de011e5ec8c3f139e011c6288bc301b60aa4406402d80c22a8a015c02b1ca62be2012c025187d007e4e78aff1815006e0028071003e011400d801f011200143e5801f00e2001401688c10a3e0f52038c0710036078c00287610f1901c600f801b000a1f2c3d68e61167e1eb4002810b18a202246378071024a0236615893918e501c600287ad011231bc60580e118e9019e2ad881e806f183c639401f83c6006e00f80370035016e018829280af2fe41b18b2a80a3235c81e87fd095601441b181231c222fe2028c7a91655007e00d8521000a007a022ca2906ce0d94581401ba056001462e902b000a006c59f403f936a11b200dc03f06c2006c8158005158a3f4c6058bd9006230fc022804b83ae273a022cac5072a1a1c09181148037006c002902b1cc22cfc5628c51072a15ac0958c3f025a40dc615860317b2011c02289ce808f048c3b982ae807f40ac002803f167d006e00d902b000a31d201fd02b000a29548158005158a0e543438047032e00fa023d02b000a006c63a8315008e0cb42f28057048e01443264047a056001456283950d0e00fe637803f18e6168430b876880631abc345855500610116264902f20663f2c1ed84708037001400d804506ca2cbc02285210952006c1b2800514e240f417890e4808b40ac0028c5d003640ac00284a91cc22cfc8688ac48063011447d401b803600c401bd02b000a2cbc55e839500b60d1a018c01b2056001462e401b800a006c0188521059e35ba018c01b2056001452a402d800a016c012d10d17e1008e4e79031187d006e815800500362cfc290801f94da35ba00dd02b1cc2001400d824714da445c8b98325073600147fc8ac517b20814639401b8c520014030801b0a3204b4290823501ad006e254801b072a3fe40828c6e80372b0c86e8ac480131a143438b1e800b0024815801f004623c43808209126e0014491801b11f20e1c876401b841223c40ee8833071a43b2002c009000a40ac00f80230e020824016801b045e009449b8a2f0f7a1f8c34e832b006224ec49e8a230f0900c630788ab0c5e240c1768607003900960028023005a40ac0048933003e006c380822f041223c443180e3127624f447c838721da24da011c01f0046009440287010452088408788c502b21e5418883ff23121e5a012c0a9003d008e003801fa0560014004801f10c622b41b088f903c60024002902b003e22b4431836111f2042445688630426008c0eb893d115a23c41c48863042602ec02540239246034c064893b0bea130c2548f36803f00940ec8009205600c401281e31c36007c59383e3220e043200fc01f004640ac0048005004a00c40f18e1b14021a0c2fa8b491ff6038c5a1869d016e2c9c83f83e30186202422587e30a321e842cb86570c5e13ac30581590236176c2ee817f016205ca00fc02503b2002481580050062280453b8211045a009434189791a6600dc58582ef02022c6c0c0801f10aa2c9a018c03103b20092018c009000a40ac01b8e1b00ce00c402380238c0a0094002902b006e008c297855b096a08d47f289a10a8e0cc41d485f10d3a2e3a023c009000a40ac01b8e1b1c9e)))) (q (q (ReplayFast.packedGroup 6 0x4946354045808a183c63640458d121a3409240438c2e011c1c140398d1a339c06c80390116021c3b18d971bc2340c15a80d310f621e430b8e808073036432f868d008600e407a804501ad03d63d980458e5a052441d40398086036402280f50cbe199401c87b302c21cb40834039808a05a402180d9008a03d432f868d0cca47f401c850d0e5a035e16680d681b3011434480d880870114344804301b309fc2f84043808a339c02190ef0372036435b8a3b039220ec01c91b680870c5402181778d121a3401081d10095010e021804502ee09e467386890052365a0bbc65f0cce465a0a4c20d093205220b0c505041a47f2022cce70d121a340228315045a17c46cb815d80b601c20abc09f02ad0116022804319ce1a24345868d0146015c0108285028a319c0ea415b882638da0abcce70d121a343b188831b2d011617680430c82034413d86370d121a2c0ab80a7008a329c6bb8e211b36002c2e084131a1a361c6c1805d0bed0116344804502ae339c01441598d16104c2068e2500160f244c08d1882af027c022c34d008705640ab831504ea0014344868b0d6e094c01a8a1f008a027c0214159858e09cc07a880682af001412841558d6e1dbc54440c58a3e03120a9c55d00f903fe63380fe828306cc0a040c58a420312037c6631899018e0378062829f01bc658414d80de33320a5c06f095905060379118802f01bc00b413b80de1c12088c091000a2852087d12f027d024604887ad02220954002810f00b62b9a088c255000a0cd40038111013e0332088c7ad012340ac12a810f019a044412a810f01210446003805a821f0d9408740918122012c066410f800a095408781d713160e5c5d28111175904060028101050e21646408a148203001c14388590dde078c00281ff02021a4408c8fab0ffa12ac2548586823b016c50a4115823a280207ec02107c6028a079c48d034503864eb860f13a9030e34283788137001c006406f800a026c037836306ce221c00988408137026c002806f030a232a04dc005116d01be815800511b9012e002818500de1a84347804b014603f428e8dd280df012c00281850026045428f8005003245c4104804b030a004c0cc8114809700140df4033801a12fc3038919114e148c019845908a61d0480b8e408067001400688eb0e3500368188005001a04e40258e6101ba00cc082802106ee110c25083e1089e107c0069031099e0634006813900660414086856b000a40c408280dd09423984025809f01c20ddc09d844307c2113a019c00d0272037473080052062012c45383db20de1c8401980c906ee110c07090e88067001447581a080470f1c1fa40218136030c59f400d827e149c48c9031099e008402980f302ca00340f383c7037a143a010c919206226ac515813f0d5621fc0378527028200142678d7102e60eac2be82c5004200341e3850d1c6219bc0f9804b01ba00cc2498dbf0045050681881a50c7204fa09dc58518b9008629384cf0042241c15e86bb1b3904d68b782d68097386c00c804a82670c3c18385f4816b0e5405a413180be003207fc3eb07e2016407f412f8b661652096ca410dc21b2a095c397220d049e13280be824b029c0028185006504861cb9006823f12a455d88b2823300145094117800a202a08ac00502a5030e0028d8a816f03ec061405b816e016a087c0052185032e0658b48821b001430f410b800a432a082c00522b50406002821681fb00140c2915a81e3032419a8013019903be0028b5281c739242048e36805300a454240e1813e187c3a4842717590376002874881a7034c31340d783a6015a014c02917490346344868d00ad03360028ba5000a2b9c50a8b5d000e00148c98b6f0d0600145d681190cc2108c23940cb967a02c605886a1019300142dc40c5800a2e02061c58f22fd02fe15c80de8177349c69286bc816f00140c28312816300140c24031873a00c2057cdab169102a621385fc814f00145d44091800a2782011c0cb0122008a051c0051c8d026e0028e44812f1bcc04b4093800a2e8a048c417081e3dca047c00504a502365d78185174502260c88a7680e341940388fd322a229da038ca551fa62b12033c19b1a6625e2030c1c909fd016e0028a0480af00148584051835e03143234047800a061404f40458e061c34321403785861c3429e4033800a1f7a018c687070e183c2fe8709208e205460686cd0a761cc2016c59b019900a610a821115ce004c50a4027842a0c9c1c4829110961eec3e28c0d09e60aec1bf4025800a2e72011ceaf08163ac200fc20d0bc1002624d814e800b00240028027000e001600f80092056001445088f706c624b200fc01f00120014450885306ca40ac496401f83c6008c52c800901a2001445088e7125a247c1c4809b0d1e007a011c1e30012001445088e707120024002902b125a247c4938691024e007e687890480130024195801f004619cc0f980070f2a052c1249189026a0ffc3cc402380120cac346801f101e052c46280a2803f0534004c00500121d8400f8023008a1e32011c1e30013007c002802503ae002200dc3b912422a92004c01f000a0094004801f00361bbc6c083a30046135c81581df01b617c42bc84010f31002600f800500120096022902b0f19002600f80050052008c0188009205604b4002815b1ade) (q (ReplayFast.packedGroup 6 0x36cc16d805d1cce17ac2da8e2b0082002490185bc80bb00e401e807f1b660024901802904aa1ae4344868b0d6e1a341f5817d1cce17ac2da805d18ce017c01a83c9028a11b400882c9196e375c68e893510e61b6203fc0010052095401e868b0826103403f8dbd1b5236b41f58b8b10220dcc2238ce51aee370416f862b117501fe206841708260004014825500721a24345868d00ba206c2f585b500fe32fc71780050b9a38e431580c90126075c00c816d015e345a03fc6b90d161adc34683eb02fa319c02f8811006a0f240a2846d00220b2442b8dd11a3224d4439816e80bb00a401e80d2800300a412a803d00720024344868b1be632cc6d0920300021ba485b8413081a37a46f68dff10220dcc2f58d7d0ef6354a000c009082637a4345840d1bda0f1c5c58981000100a634480390052017403f85f51ccd01fe34485f510350176344805c80531a24014805d8bea333a014c689007203442fa8e6700520172021c04300fe329c12f8d7680ff099412b4043801232cc6be825b1b4100f600486890d6e1a3401e807f0bda24540218d9705a20572021c0090d6e1a340fa804280ff0024045803d00fe0a22045c00503ea09c401e80090f5500f601c80090d121a2c35b868d011602ec058803d199e33142e885cf04e232f466982d7194e10143158cbb019603240be8059067a075c5e8403d81620aac05d808b00720024344868b0d6e1a3401e85d10b9e09c416b8e0f01ae39ac71f82df090a102420789571c560dec1d783b507d603fc3db86e90146111c1de8e5109f240bc21640d78d121a342068e4d05be18ac4ab83af019100f601c80bb0116399c06b8e810bae00f206bc2550cc6197c30580d90bb502c605d8255011600e406b80b10ba2175c7338e8101b3036440d8d9681b318ac16f868b082638dc1f58b8b088e22ec68140b18072035c05d808b007a173c1388e0f016239342068e6a81631a2c0588e3f090a1024715837b07d61ba4375844709f21b3c04c8cf70f6e394417c83c1085e17e46eb40b18d121a3405840d78176022c01c86890d1a333c66285cf04e2334c65380b18c56024c058913e81a300e434485f5007902ee068808b007217442eb8e6701763a02068c03901a2173c01e40d18cc6197c344914e817718ac0488118811700e40048dff1be632cc2e8840d1bd901766cb80090d121adc34682d702b900e601c80090d12034406b85eb0bea022c664805d1976101c0428cbc80bb329c66480090d721a2c35b83eb08c201f416b805d095e12dc05ac1d101b5022e344803901a2035c2fa80090bd6021412a80090d16022c05a8df70176390a06bcccf1b2e39c401780b4802b175c38b801481a7002414040d182ce03ec19485930986122c41d40bb881238bc1f58461088e02fc67d40b580121a2c20a840f1c4a37b41f5846104ca111c05f8cf08117329c6c3840f1b21015602a8c4680bb1a2c06291fe805f1ae435b802f23ea01741a280ba80ff1a242f5404390be08b201cc209093e010c01c8cbb00fe0fdc24580810cbe1a24345868d0042028c2b787c30882111420c851902160d1468b91a3021a057c452407f8cc6197c34480e31c4a0c34207831b1c5d00e6345868d00be47d403f8cbd01a2051415583eb0122111c01c407f81a6017c05a8cc1078211f40048cb323ea022c10486b90cc6197c344868b0d6e1a341f58c67088e01f4230814505a6325c1458ccf04e20c34655860b008a032401080a321ea04f4082842f0b6601d403f40d38d160fac34680d1028a0aac02f91f50122198c32f8689088e118406f840f1a0633ec18d830c81a3017c65440b58d160f2422983f2814f017c004868b0d6e1a3411680d50e6a0fcc23081348087010c045c68d045a042400486630cbe1a24002809100ae016c836804514aa17d408085dd0249010e344868b0d1a03f400483bb037603ec02180051a62022c13881f504a6404424580da8117002402186630cbe1a24143808109160c32040c1e31c45010e1ed86b90d6e123c021807108de0112038c6890d161a3407e404580122072021c04303c61302021c6890d161a3401080a307ca037201cc46101be33c2017c4151c6d00a65c5815a803f01c46c8400980120ee40028009003e131c5fd401f8012073c07c80290432002432f80910052198c344868d1a9e160480885e104ea04cc02d89ed14be28047b08a54801300a4331800501a2002467385e5062e469c0ab80db0d121a2c33f868d0042028c0bb81d12112041408583e30f8e00bc817800b067a043424f8b0b030e1f5a004cfe701a200a417686b90d121a2c34680210192028c01c827b04ea0554004811f020a0744295801f0b290026344868d0d16028c01080d10052198c32f856900121df419181d1020900e6344868d0d16028c064802101a20bb435c86b7007215a41f1877d1c6e04141f581d10aea01f419140398d1a1a2406486890d1a1a2c05180210d721adc1f1811f1c6e04141f581d10a5601f4097401f8cc6197c040801e805300e434485eb008a1a243468043014e00e401480c90c2218847404029808e1a2434683070052032c05a8ad080530014344802909c5011e04880050d121a3408e404580861a243468b3f012229540108307158a0e5401c8c75014e1844349867f0259010e01c86211d021a243468043008a) (ReplayFast.packedGroup 6 0x1a24345868d0cca004403d800b02160eec6988353028d002e00280090d121a3400f804b004234c4005401f8d161a24346801f010e002c0828021014600a4844800e80170004022816b001500a6000801100f21a2c34680711c5e0fac1f880a508c2215c005c00b1a41007e0048001002201ec35b8cfb0052007c16b4029801237dc00086890d1a00a46c882b914ee0cf40b58d208053000400fcfe91ce10046048800100121a2434586b70d1a0134327805b05ae465400f400380021a2c8fb4001800600bc0088029081e105420b8001007e12d471f4003805e004401480030002163c00486b7007100be0088029081e146400180010012197c35b8665006a144c017803984ce191c1b98cac805f004401485190006103c01a8173002200a432f85190d161a243328003081e00d4289802f091a0314000868d0122042c8ca81d710ae359a01ac3450a12057c68c40298052004400080090d6e099c3238cc50816104465e8373197500a6008851900061ae434586b7016e01f44004011800600446648041197a00a465d8405198a162c4e9843680531a2c1f5800900021adc01a802908c2191c1a58002806b004401a8029812200a201ac5b50d160fac0048cb30006000435b868d08c201643db82670c8e33141f88cc10bca126c2e7803908ea03546558ca7029e06a423340298d161adc1f5844700220024346802918ce051401a85d88053325c0048cb3000218a435b8ca705ae22ec16d82d919560be4657401180060024345803b092e00440208df71c5e0fac5c583c71fb6111c67d8c67005202fc6c8404189fa000a008c03b0006002400884fd1bed004601d841300be000c00080e5008612d427e8e710c6a39d416f85091a9600443e78d070ba235ac0568db68023000c01d841300be000402184fd1ce214246a586351cea0b7c25c844701ca010431486891caa0efc03883af00c217c412a801080c312040018497000218a42da85d1022636dc2fc82e71bb6018470b405f800613f472f4043816e000a01dc003007600fc2098409016e38fa01fc68b07d6000c05b805e807700ec01f8009081237b400080e3082638fc31a8e4d05be18a40488009081237b40208011075e01c201fc04301c61a2c35b86b900fa000c000800900be37a471284b901ca18d471c850105be121469f845701e6358201dc44700121a2c346803b1c8637b401f846119e2018c06f82ab057217fc6c34063801237b412a8265014e361a01fc0091bda039434586b70d7201f4001800104ce191c2808d41007e11b402c83f1006a018c6d6825f0dbe382c076835280c7173c047403f82b238fa01dc68b02fa000c206803b0b1a1a2c0be840d0076111c00180090a0200fc6f98d4700c639441e487b718ce33dc0938d8c80c710340048df300021adc32382670d1605f435c807d0006107c23e846d00b20fc401a80650b9e018c6d981a90299019600492030cce1a242f8808f04aa36cc88b86df1c261bec0ef835280c7000c24d86b90cca15f406d809d031500fe0018fd508c2114c34580030d6e1ae403e80010af600fa01dc4470006000400486b90cbe199472f8df7096a114c23080e51caa33ec01d85131a4614d40c58707032a025a021c0bd082a3572014c265008617446cb401581221a24345868d00b6253c8ca81151a41000e01480150005017671783451a2d005600283a102ce2002001c0290012197c33285111076122c001852b13a62084038401181ca1f62001c0010052004432f86650a2220ec02e848b001201946f480e50122001469f81b3020636a400a8e3905be121c0a0800300c50196014883b00121a24345868d1fba0f1c633808500b6044202ec48b00121a2c6fd809109aa111c02e8e3317160f1c6338cff017e364a02ec68d012200246fd80e50c521a24345804100ee39e437886350dba39f416f8303075e03f2008c65f0cca00442888011199600a441d852b0916327c0d986890d161a344e9816d0b76326c2238bcf0e1e1b3c02e8cbb01fa03ec248405d801232cc3458b8b078e319c64b8099194d00460b38011199100a6014805d00ca327c67e8cc880cb002400082670d6e191c02e8065005201d472f81630016347203ac0090002099c35b864700ba0194014865f0cca1034209807506e60bfc0058d1880eb38bc282805e80cb351c41d83731945017e7128e2b081a32ea02ec05f00ca01740d98e630826332a032c0091be6104c659405d8d6e0024000805d04ce17940a1883b0f9e191c02f8d09077a00d4032862900fe33146658cc10072112403a82db011e32aa03ac4790276052c03a856b085901fe2098e631ca211fc047814d1b65017e004800100ba1adc3238267028620ec684803506e617947158cbb1bd238cc23c81b3029a023c6d4405d8286000400486b70c8e099c344883b0b9a17c2014c65f0cca146401481430a2100e6004805c805300a401c405da40603a465940398002331401c803d868a347201cc0090d6e191c133865f0cca32b41b982fe8053105c64f8011868a057c64d4001805200f400482810d1601740008cbb02fa0fac01c86b90d6e1a34633805f006a0f240a2846d0022338c67540018072017466280010d121a2c3468405197a333c2f585cd19a618ac00280c90126075c1f1801918910176000802904aa00f401c868900fe))) (q (ReplayFast.packedGroup 6 0x44307803702461a141bb844500360052008c05100760234031839d0e6200c42fe86cd02ea002c20f8010802700a400e80010d0a01fc06187cd09ea10f401e800100a201fc37088150c1e0e743ea90a501521b3432a841f0ad2064c0ba809f014900060028013066a028c0098095008a033c0008687008208140284001809a033c00c8045002602ac00f8073000202740188050803f0cd4015868710121e8400a83e5003e00b419e801a8027016c009802e8033008c04c8047003a013c0198019004e0052027c01d0046011c1c780331b4e411c6068327071e3ebc1458057110a0054104802c804f009c0284047802a008c02e8075005600cc6d39047181a001406780570da20a2c0168015041208544428046807b00140264037800a033a019c0a70053028c011c013066a022200ec0050089006e3418a410ca638a2008c569000500361a48053206200f41048015002200342b9807b009d0046293803300a640c401e84cf00aa00dc18380290252008c29b801109761aec1dd801d02d6077c0dd801b0fde03041fd84fe804700a401b8053060e00f410e834900aa149c00284cf00be181c0b5802302be16ac18c405f807a014c01b821d07b60c1c1a4803300aa001c29390310412005400e82350ade1ef43f1900701320e5c031806100be02340fb40298692001c04c9031007a082400a8005027e0f6c8038397005100de0038527007a133c06a8037026204fa01bc03d000e0354084834900a601542fa85272062005409b81fb03f207d4033816b006e0f6c04d4067a2aa02cc21c403380a60d240f1803280a700f402980130ae604e40874053869200f41048015010a013e8768050807b20a402981e30692013c01e807d206220a404c80150aa600941ed84a900a204ac02f405386920054029903100f6025a029c04f007a0d241ed88a70aa601f2027c349002a133c414852700a6013c1ed83e10a6e0372027c82900a6013c0338349206201ec8038014809f20a41a4903100a601ec00a804f0019019e1a4903100f6005403380a10125019e818855307b60d2403d806880a720a4029805500cd00f61a4803d000e40c409c807f00da04fa027c55307b6025a01ec0ad009e00f425d80538692023c00a805307b60f84037807101d6054201ec1e30692003445383db002a076434180dd0032114401e404f809e15842af80ad8692154c1ed9031002a026e0288081220d019e1a4855307b6014e00a8085012d013e02983492062013c09f8011023604e435d80ad00ce026a056d0310692003409982d703be08fa04dc015013602861f080968137024c05c806e809f0d24818801507b6028404d8007009e025a050c3db206201b41a48015010a023c04c839700a2164402f406d87b60d24034c0970029014e02980a10a4e01a40088fa700463e74207816b1d95014e05680e70a4e3e747d3806d081e0f241f780531d9502b67d28349000a01cc1a4842700a102ae19a80c8807b045c01e402f812200ba053c3e3002900b6016805080070a7c00140a5839a000a050c5550005027e26b8002813b1abc0014077812201da04cc00500b50196009809100c900e60098038812f441c0284095864e0112049c06f042a01c2047c055001900e6048803880ab00140ef8d81127a2eac3a34051800a0142004c00900a900660048018802b002400a408d80120382045c00901e1022600480cc810f0024044402b801200aa012c0090049021600480a080cf00240334081801202aa03fc0090129013e004804e80fb0024063407b8012386a03cc009115101de004837080eb00245e0407380122df2038c009155901be0048b1a80cb00244a74063801226ca030c0091391017e00489d680bb0024585405b80122b9a02cc009164d01460048bac809b00245b7404b80122aca023c009155501160048b5c808700245e5404180122a1201fc009175d00f600489a8807700244cd4039801228da01ac00912f100be0048a14805300244c54021801226f200fc009175a183c5d74009800a002200cc005150900560028ba48023149c385400180021d3a005c5570005002604f818503c62e5c29081d7030a00244c283971add0026003818515bd000e8158003000a00240c28b8c8007002c00181d702190026004810c8017001400580191719002e8158b948007004c0014009800a004c0488a0a8007024452340018006002c00080090d161adc0088647002a007c02985f7004239242058e66802b00440018001082205ac01e401180060004344868b0d1a03dc014848b002a042c051851f002202d200ac0290916000407b80030a32002c004865f0d6e19940e781d703c602040b2816b002a1b043228d6703ca43aa014c0030a3237340004003800605940004003805e39c401a802f001237dc0058e750052199c34485f5004217ac7e38003092e38bc0388081011a18ac72f4035801600bc73a80091bee0b7c00086b70c52191432380511b22011c12a82771b6e350c03c91530e9a44f467d8cdd1c5e01c41d7823921c500be0b880008043002c0104029800205c432f86650a210086000865f0d1217d413b806e8017002c344868d0d16078c000805700f2197c33280210bee01ca010c00b03c601c400fc00102e205ac02e40118d161adc0a981d910fe19b2005c00102e2001400080090cbe) (q (ReplayFast.packedGroup 3 0x24400081d70032005c0f1851b002a0f8c0088001000a01541d790c70e8609b410a812080330014000805503ae004404280151b4e01640258021008620241bc875509e613d40418050802f0014000801507c601540eb8011010a0ebc3e3808700d61ebc02482150416132c2668079002e1d6403b4005800a00fa009c1d70001004600380008017078c000c0190002022a001c00f0029000601e80290026000400c80110006019401a400380320004009802900220144342860f000201fc00e837909ea1b8440a839d0bfa2904366841f0caa15a40c9809902ea05e401c800b00050046342805100fe0de427a86e1102a) (ReplayFast.packedGroup 1 0x40ac00680010006001c04c4003800a002c077804300260cd40408002800b002c01280150d0e0e2400286290952003c0048888800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41098 : (runProg 6 (evenMask 217) (s41098,get4 s41098 0) p41098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5086,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1808 107),(R Z5632 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6528 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4246,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5216 u27 27) u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z5878,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6710 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1206,Z5345,Z1206,Z1206⟩,⟨(R u107 Z2222 107),Z6092,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3386,(R Z6990 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z623,(R Z4956 u27 27),Z623,Z623⟩,⟨(R Z1470 u61 61),(R Z5466 u27 27),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6368,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3654,(R Z7789 u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4062 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z5113 u93 93),Z895,Z895⟩,⟨Z1873,Z5733,Z1873,Z1873⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6598,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4292 u114 114),Z290,Z290⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),Z5240,(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2041 36),Z5964,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨Z458,Z4666,Z458,Z458⟩,⟨(R Z1232 u87 87),Z5377,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u36 Z2259 36),Z6154,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3452,Z7388,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z680 80),Z4984,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1574 u27 27),(R (R (R Z5495 u27 27) u114 114) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z6406,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7830 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4131 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),Z5167,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1921 u117 117),(R Z5779 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2923,Z6636,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z314 7),(R Z4338 u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1102 u54 54),Z5296,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2080,Z6006,Z2080,Z2080⟩,⟨(R u63 Z3229 63),Z6864,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z491,(R Z4906 u27 27),Z491,Z491⟩,⟨Z1313,(R Z5408 u117 117),Z1313,Z1313⟩,⟨(R (R Z2318 u46 46) u61 61),Z6206,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,(R Z7603 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z5036 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5519 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6446,Z2632,Z2632⟩,Z3780⟩⟩,⟨⟨⟨Z87,Z4183,Z87,Z87⟩,⟨(R u28 Z978 28),Z5190,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,Z5844,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z6676,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4384 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5322 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨Z3331,Z6893,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z574 76),(R Z4933 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1405 28),(R Z5433 u27 27),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2391 126),Z6262,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z7674,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5065,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1724 36),(R (R Z5581 u93 93) u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2665,(R Z6486 u52 52),Z2665,Z2665⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z864,(R Z5092 u27 27),Z864,Z864⟩,⟨(R u36 Z1822 36),(R Z5640 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6572,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4256 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5224 u93 93),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2007 71),Z5906,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6741,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4576 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1220,Z5349,Z1220,Z1220⟩,⟨(R u107 Z2233 107),Z6104,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3413,Z7064,Z3413,Z3413⟩⟩,⟨⟨Z632,(R Z4963 u27 27),Z632,Z632⟩,⟨(R u62 Z1507 62),(R Z5470 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2482,Z6376,Z2482,Z2482⟩,⟨Z3663,Z7799,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5121 u114 114),Z907,Z907⟩,⟨Z1885,(R (R Z5739 u114 114) u117 117),Z1885,Z1885⟩,⟨Z2878,Z6608,Z2878,Z2878⟩⟩,⟨⟨Z295,Z4305,Z295,Z295⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5244,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2047 36),Z5976,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6834,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4682 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),Z5390,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2274 107),Z6168,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3488,Z7496,Z3488,Z3488⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5501 u27 27),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2570,Z6418,Z2570,Z2570⟩,⟨Z3737,(R Z7848 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5172 u114 114),Z958,Z958⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨(R Z2929 u128 128),(R Z6646 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4346 u27 27) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z5304,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6874,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z516 u12 12) u27 27) u43 43),(R Z4915 u114 114),(R (R (R Z516 u12 12) u27 27) u43 43),(R (R (R Z516 u12 12) u27 27) u43 43)⟩,⟨(R Z1339 u94 94),Z5415,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,Z6216,Z2342,Z2342⟩,⟨Z3545,(R Z7621 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R (R Z5545 u93 93) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u52 52),Z6458,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4197 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),Z5197,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1972,Z5850,Z1972,Z1972⟩,⟨(R u121 Z2954 121),(R Z6684 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4405 u93 93) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5327 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),Z6056,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z6897,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z581 76),Z4939,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5438 u27 27),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2401,Z6276,Z2401,Z2401⟩,⟨Z3609,Z7769,Z3609,Z3609⟩⟩,⟨⟨Z811,(R Z5069 u117 117),Z811,Z811⟩,⟨Z1756,(R Z5602 u114 114),Z1756,Z1756⟩,⟨Z2710,Z6502,Z2710,Z2710⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z5098 u27 27) u117 117),Z877,Z877⟩,⟨(R u36 Z1829 36),Z5645,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2830 63),Z6580,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z259,Z4270,Z259,Z259⟩,⟨Z1032,(R (R Z5229 u93 93) u114 114),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z5934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6775,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4630,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5366,Z1224,Z1224⟩,⟨(R u107 Z2238 107),Z6124,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3425,Z7147,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u93 93),(R Z4969 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 Z1515 62),(R (R Z5484 u27 27) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u80 Z2495 80),Z6386,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3670,(R Z7810 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z914 u114 114),Z5141,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6616,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4314 u27 27) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,(R Z5271 u114 114),Z1079,Z1079⟩,⟨Z2059,Z5984,Z2059,Z2059⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6851,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),Z4702,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),Z5398,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),Z6182,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z5009,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1607 28),(R Z5510 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2585 u54 54),Z6428,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u87 87),(R (R Z5179 u114 114) u117 117),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5826 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4352 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),Z5310,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6024 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z6883 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z522 76),Z4921,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,(R (R Z5423 u27 27) u93 93),Z1384,Z1384⟩,⟨Z2347,(R Z6228 u52 52),Z2347,Z2347⟩,⟨Z3551,Z7639,Z3551,Z3551⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5047 u117 117),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5561 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6466,Z2649,Z2649⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4221,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z5202 u114 114),Z1000,Z1000⟩,⟨Z1976,(R (R Z5857 u114 114) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2958 121),(R Z6694 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4416 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,(R (R Z5334 u93 93) u114 114),Z1195,Z1195⟩,⟨Z2183,Z6074,Z2183,Z2183⟩,⟨Z3357,Z6928,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4946 u114 114),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5454 u27 27),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2417 63),(R Z6286 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3619,Z7775,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z828 1),(R Z5074 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5611 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6512,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,(R Z5107 u93 93),Z885,Z885⟩,⟨(R (R u36 Z1839 36) u52 52),Z5710,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u63 Z2839 63),Z6588,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z270,Z4282,Z270,Z270⟩,⟨Z1046,(R Z5233 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5956,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z6801,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R Z4636 u117 117),Z436,Z436⟩,⟨Z1228,Z5370,Z1228,Z1228⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3443,(R Z7330 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4976 u93 93),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u62 Z1520 62),(R (R Z5490 u27 27) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),(R Z6396 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7821 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4124,Z35,Z35⟩,⟨(R Z938 u27 27),Z5150,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1902,(R Z5770 u117 117),Z1902,Z1902⟩,⟨Z2914,Z6626,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),(R Z4320 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5288 u117 117),Z1088,Z1088⟩,⟨Z2072,Z5996,Z2072,Z2072⟩,⟨(R u126 Z3205 126),Z6856,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4722,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1299 28),(R Z5403 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2308,Z6192,Z2308,Z2308⟩,⟨Z3509,(R Z7576 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5017 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5515 u93 93) u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4174 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z972 28),Z5184,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R Z5833 u117 117),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6664,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4360 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5317 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6030,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4926,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1390 u92 92),(R (R (R Z5427 u27 27) u93 93) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2384 126),Z6248,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3582,(R Z7658 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5057,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1706,(R (R Z5575 u93 93) u114 114),Z1706,Z1706⟩,⟨Z2659,Z6476,Z2659,Z2659⟩,Z3821⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4236,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1008,(R (R Z5208 u27 27) u93 93),Z1008,Z1008⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z6702 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4464,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1202,(R Z5338 u93 93),Z1202,Z1202⟩,⟨Z2188,Z6084,Z2188,Z2188⟩,⟨Z3378,Z6977,Z3378,Z3378⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨Z1459,(R Z5459 u27 27),Z1459,Z1459⟩,⟨(R u107 Z2438 107),Z6352,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,Z7781,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),Z5081,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R Z5626 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,Z6520,Z2735,Z2735⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5088 u27 27) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),Z5633,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2812 126),Z6530,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5218 u27 27) u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z5890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6712 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1207,(R Z5346 u114 114),Z1207,Z1207⟩,⟨(R u107 Z2223 107),(R Z6094 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3388,Z7001,Z3388,Z3388⟩⟩,⟨⟨Z624,(R Z4959 u27 27),Z624,Z624⟩,⟨(R Z1471 u61 61),(R (R Z5467 u27 27) u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6370,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3656,Z7790,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4064 u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z5116,Z901,Z901⟩,⟨Z1874,Z5735,Z1874,Z1874⟩,⟨(R (R Z2874 u87 87) u117 117),Z6600,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z292,Z4294,Z292,Z292⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5241 u114 114),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u36 Z2042 36),Z5966,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u28 Z3081 28),Z6813,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z459,Z4668,Z459,Z459⟩,⟨(R Z1233 u87 87),(R Z5378 u117 117),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u107 Z2269 107),Z6160,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3454,Z7394,Z3454,Z3454⟩⟩,⟨⟨Z683,(R Z4985 u114 114),Z683,Z683⟩,⟨Z1585,(R (R Z5496 u27 27) u114 114),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R Z7832 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z5168 u117 117),Z945,Z945⟩,⟨(R Z1922 u117 117),Z5781,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2925 u128 128),Z6638,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4340 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5298 u114 114),Z1103,Z1103⟩,⟨(R Z2081 u100 100),Z6008,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3230 63),Z6865,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z493,(R Z4907 u93 93),Z493,Z493⟩,⟨Z1322,Z5410,Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6208,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,Z7605,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),(R Z5534 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2634 u52 52),Z6448,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4184,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),(R Z5193 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6678,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5323 u27 27) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z576 76),Z4935,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1407 28),(R Z5435 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2393 126),Z6264,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3594,(R Z7687 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5066,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1726 36),(R (R Z5582 u93 93) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2697,(R Z6488 u52 52),Z2697,Z2697⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z871,(R Z5094 u27 27),Z871,Z871⟩,⟨(R u36 Z1823 36),(R Z5641 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2825,Z6574,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5225 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5910,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6743,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4580,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,Z5350,Z1221,Z1221⟩,⟨(R u107 Z2235 107),Z6108,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3415,Z7114,Z3415,Z3415⟩⟩,⟨⟨(R Z646 u93 93),(R Z4964 u27 27),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 Z1509 62),(R Z5471 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2485,Z6380,Z2485,Z2485⟩,⟨Z3665,(R Z7801 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,(R Z5123 u117 117),Z911,Z911⟩,⟨Z1888,(R Z5741 u114 114),Z1888,Z1888⟩,⟨Z2888,Z6610,Z2888,Z2888⟩⟩,⟨⟨Z296,Z4306,Z296,Z296⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z5978,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3121 u92 92),(R Z6837 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z472,(R Z4686 u114 114),Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5391 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6172,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3489,(R Z7499 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z5005,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5503 u27 27) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6420,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u87 87),(R Z5174 u117 117),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1928,(R Z5819 u117 117),Z1928,Z1928⟩,⟨(R Z2930 u128 128),(R Z6648 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4347 u27 27) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨(R u57 Z2091 57),Z6018,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6876 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),(R Z4917 u117 117),(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5418 u27 27) u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2344,Z6218,Z2344,Z2344⟩,⟨Z3546,(R Z7625 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5043 u114 114) u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5549 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6460,Z2642,Z2642⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z993 u52 52),Z5198,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1973,(R (R Z5853 u114 114) u117 117),Z1973,Z1973⟩,⟨(R u121 Z2955 121),Z6686,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4406 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5329 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),Z6060,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4941,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R (R Z5439 u27 27) u117 117),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u63 Z2404 63),Z6278,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3610,Z7770,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),Z5070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5603,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6504,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R Z5099 u27 27),Z879,Z879⟩,⟨(R u36 Z1831 36),(R Z5647 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2833 63),Z6582,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z267,Z4271,Z267,Z267⟩,⟨Z1038,(R Z5230 u93 93),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z5942,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6777 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4632,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1225,(R Z5367 u114 114),Z1225,Z1225⟩,⟨(R u107 Z2239 107),Z6128,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3427,Z7153,Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R Z4972 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 Z1516 62),(R Z5485 u27 27),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u80 Z2498 80),Z6390,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3672,(R Z7813 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u114 114),(R Z5142 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1897,(R Z5764 u117 117),Z1897,Z1897⟩,⟨Z2905,Z6618,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4316 u27 27) u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1081,Z5275,Z1081,Z1081⟩,⟨Z2064,Z5986,Z2064,Z2064⟩,⟨(R u126 Z3197 126),Z6852,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4704,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z5399 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z6184,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,(R Z7520 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z5010,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),(R Z5511 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6430,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4168 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R Z5180 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1951,(R Z5828 u117 117),Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z6656,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4354 u27 27) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u94 94),(R (R Z5313 u27 27) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z6026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4922 u27 27),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1385,(R (R Z5424 u27 27) u93 93),Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z6232,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7641 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z794 80),Z5048,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6468,Z2651,Z2651⟩,Z3805⟩⟩,⟨⟨⟨Z141,Z4222,Z141,Z141⟩,⟨Z1002,Z5203,Z1002,Z1002⟩,⟨Z1977,(R (R Z5858 u114 114) u117 117),Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z6696 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4428,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1197,(R Z5335 u93 93),Z1197,Z1197⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨Z3372,Z6955,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4947,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1449,(R Z5456 u27 27),Z1449,Z1449⟩,⟨(R u107 Z2428 107),(R Z6288 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z830 1),Z5077,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1763 u114 114),Z5612,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2717 u100 100),Z6514,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z5109 u93 93) u114 114),Z887,Z887⟩,⟨(R (R u36 Z1841 36) u52 52),Z5712,(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨Z2848,Z6592,Z2848,Z2848⟩⟩,⟨⟨Z287,Z4288,Z287,Z287⟩,⟨Z1047,Z5236,Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6804 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4642,Z440,Z440⟩,⟨(R Z1229 u87 87),Z5371,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u36 Z2253 36),Z6148,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3445,Z7339,Z3445,Z3445⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4977 u93 93),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1553,(R Z5491 u27 27),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6398,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,Z7823,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5151 u114 114),Z940,Z940⟩,⟨Z1908,Z5772,Z1908,Z1908⟩,⟨Z2916,Z6628,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z308 7),(R Z4328 u27 27),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u54 54),Z5290,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z2077 u100 100),Z5998,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3207 126),Z6858,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z483,Z4724,Z483,Z483⟩,⟨(R u28 Z1300 28),(R (R Z5404 u114 114) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,Z6198,Z2310,Z2310⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5018,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5516 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2629,Z6440,Z2629,Z2629⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z5185,Z973,Z973⟩,⟨Z1959,(R Z5840 u114 114),Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z6668 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4362 u27 27),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1135 7),(R Z5319 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6032,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3324,Z6889,Z3324,Z3324⟩⟩,⟨⟨(R u107 Z535 107),Z4927,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1391 u92 92),(R (R Z5428 u27 27) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z6252,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3585,Z7659,Z3585,Z3585⟩⟩,⟨⟨(R u80 Z798 80),(R Z5058 u27 27),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1712,(R (R Z5577 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2660,Z6478,Z2660,Z2660⟩,Z3823⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4240 u117 117),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1009,(R Z5209 u27 27),Z1009,Z1009⟩,⟨(R u7 Z1987 7),Z5866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z6704 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4524,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1203,Z5341,Z1203,Z1203⟩,⟨(R u107 Z2217 107),Z6086,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩,⟨⟨Z615,(R (R Z4952 u27 27) u93 93),Z615,Z615⟩,⟨Z1461,(R (R Z5460 u27 27) u117 117),Z1461,Z1461⟩,⟨(R u107 Z2440 107),Z6356,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3649,Z7783,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R Z5082 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1802 107),Z5627,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2738,Z6522,Z2738,Z2738⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5089 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1819 36),Z5636,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2813 126),Z6532,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4254 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5220 u27 27),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1996 7),Z5898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4568 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1208,Z5347,Z1208,Z1208⟩,⟨(R u107 Z2224 107),(R Z6096 u52 52),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3390,Z7004,Z3390,Z3390⟩⟩,⟨⟨Z625,(R (R Z4960 u27 27) u114 114),Z625,Z625⟩,⟨(R Z1472 u61 61),(R Z5468 u27 27),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6372,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3658,(R Z7796 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z5117,Z902,Z902⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6602,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z293,(R Z4298 u117 117),Z293,Z293⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5242,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u36 Z2043 36),Z5968,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6816 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4674 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨(R u107 Z2271 107),(R Z6162 u52 52),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3456,(R Z7397 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z689 80),Z4986,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5497 u27 27) u114 114),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),Z6414,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7835 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z947,Z5169,Z947,Z947⟩,⟨(R Z1923 u117 117),(R Z5783 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2926 u128 128),Z6640,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4342 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z5301 u114 114),Z1105,Z1105⟩,⟨(R Z2082 u100 100),Z6010,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3231 63),(R Z6867 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4910,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5412 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2332,Z6212,Z2332,Z2332⟩,⟨Z3531,Z7607,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z5038 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2635 u52 52),Z6452,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4192,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z5194 u93 93),Z982,Z982⟩,⟨Z1969,(R Z5847 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z6680,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5324 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4937 u27 27),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u28 Z1409 28),(R Z5436 u27 27),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2394 126),Z6268,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3596,Z7697,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z804 80),(R Z5067 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1729,Z5598,Z1729,Z1729⟩,⟨Z2699,Z6492,Z2699,Z2699⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R Z5095 u27 27),Z873,Z873⟩,⟨(R u36 Z1825 36),(R Z5643 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2826,Z6576,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4264,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5227 u93 93),Z1025,Z1025⟩,⟨(R u71 Z2012 71),Z5918,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6752,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5363,Z1222,Z1222⟩,⟨(R u107 Z2236 107),Z6114,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3422,Z7137,Z3422,Z3422⟩⟩,⟨⟨Z647,(R Z4966 u93 93),Z647,Z647⟩,⟨(R u62 Z1510 62),(R (R Z5482 u27 27) u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u80 Z2487 80),Z6382,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3666,(R Z7806 u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z912 u114 114),Z5125,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1893,(R Z5743 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6612,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z297,Z4308,Z297,Z297⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨Z2054,Z5980,Z2054,Z2054⟩,⟨(R (R Z3123 u92 92) u128 128),Z6848,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z476,(R Z4688 u114 114),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5393 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6178,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3498,Z7508,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z5006 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5504 u27 27) u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6422,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u87 87),Z5175,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u57 Z2933 57),Z6650,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4348 u27 27) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,(R Z5307 u117 117),Z1115,Z1115⟩,⟨(R u57 Z2093 57),Z6020,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6879 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z4918,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨Z1378,(R (R Z5420 u27 27) u93 93),Z1378,Z1378⟩,⟨Z2345,Z6224,Z2345,Z2345⟩,⟨Z3547,(R Z7630 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z787 80),(R Z5044 u114 114),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1695 65),(R Z5559 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z6462,Z2645,Z2645⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4204,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,Z5200,Z997,Z997⟩,⟨Z1974,(R Z5854 u114 114),Z1974,Z1974⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4407 u93 93) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1182,(R Z5330 u93 93),Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z6066,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,(R Z6899 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4942,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5440 u27 27),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R u63 Z2411 63),Z6280,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3611,Z7771,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),Z5071,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),Z5606,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2714 u114 114),Z6506,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z5100 u27 27),Z882,Z882⟩,⟨(R u36 Z1833 36),(R Z5648 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2834 63),Z6584,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z268,Z4272,Z268,Z268⟩,⟨Z1041,(R (R Z5231 u93 93) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2019 71),Z5950,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6793,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4633 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1226,Z5368,Z1226,Z1226⟩,⟨(R u107 Z2240 107),Z6136,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩,⟨⟨Z652,(R (R Z4973 u93 93) u114 114),Z652,Z652⟩,⟨(R u62 Z1518 62),(R Z5486 u27 27),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2501 u128 128),Z6392,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3675,(R Z7815 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z916 u114 114),Z5145,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1898,Z5766,Z1898,Z1898⟩,⟨Z2910,Z6620,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z304 7),(R Z4318 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5286 u114 114),Z1082,Z1082⟩,⟨Z2070,Z5988,Z2070,Z2070⟩,⟨(R u126 Z3198 126),(R Z6854 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4709 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,Z5400,Z1288,Z1288⟩,⟨Z2295,Z6188,Z2295,Z2295⟩,⟨Z3505,Z7531,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1617 28),(R Z5513 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2613,Z6432,Z2613,Z2613⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4171,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R Z5181 u114 114),Z970,Z970⟩,⟨Z1952,Z5829,Z1952,Z1952⟩,⟨(R u57 Z2941 57),Z6658,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4356 u27 27) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u94 94),(R Z5314 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z525 76),(R Z4923 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1388 u92 92),(R (R (R Z5425 u27 27) u93 93) u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2380 126),Z6240,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z7652,Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5052 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1703 65),(R Z5563 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6472,Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4224,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1003,(R Z5204 u117 117),Z1003,Z1003⟩,⟨(R u7 Z1981 7),(R Z5860 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6698,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4432,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R (R Z5336 u93 93) u117 117),Z1198,Z1198⟩,⟨Z2186,Z6080,Z2186,Z2186⟩,⟨Z3373,(R Z6957 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4948 u117 117),Z599,Z599⟩,⟨Z1450,(R Z5457 u27 27),Z1450,Z1450⟩,⟨(R u107 Z2432 107),Z6292,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3644,Z7778,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z5078,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5614,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6516,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,(R (R Z5111 u93 93) u117 117),Z891,Z891⟩,⟨(R (R u36 Z1844 36) u52 52),Z5715,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2857,(R Z6594 u52 52),Z2857,Z2857⟩⟩,⟨⟨Z288,(R Z4289 u114 114),Z288,Z288⟩,⟨Z1049,Z5237,Z1049,Z1049⟩,⟨Z2024,Z5960,Z2024,Z2024⟩,⟨(R u121 Z3059 121),Z6807,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,Z4644,Z446,Z446⟩,⟨(R Z1230 u87 87),Z5375,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2254,Z6150,Z2254,Z2254⟩,⟨Z3446,Z7366,Z3446,Z3446⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4980,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u63 Z1557 63),(R Z5492 u27 27),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2515 57),Z6400,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3707,(R Z7825 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u27 27),(R Z5153 u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1919,(R (R Z5775 u114 114) u117 117),Z1919,Z1919⟩,⟨Z2917,Z6632,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z309 7),(R Z4330 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1100 u54 54),(R Z5292 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2078 u100 100),Z6002,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6859,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z485,Z4904,Z485,Z485⟩,⟨(R u28 Z1302 28),(R Z5405 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,Z6200,Z2313,Z2313⟩,⟨Z3519,(R Z7586 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5019,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1659,(R (R Z5517 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2630,(R Z6442 u52 52),Z2630,Z2630⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4181,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z975 28),(R Z5187 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1961,(R Z5841 u114 114),Z1961,Z1961⟩,⟨(R (R u57 Z2948 57) u61 61),Z6672,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z334,(R Z4363 u27 27),Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5320 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),Z4930,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1392 u92 92),(R (R Z5429 u27 27) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),Z6258,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3586,(R Z7665 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R u80 Z800 80),(R Z5059 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1714 36),(R Z5578 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2661,Z6480,Z2661,Z2661⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4242,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1012,(R Z5212 u27 27),Z1012,Z1012⟩,⟨(R u7 Z1990 7),(R Z5869 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6706,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1204,Z5342,Z1204,Z1204⟩,⟨(R u107 Z2220 107),Z6088,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,(R Z6980 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4953 u27 27),Z620,Z620⟩,⟨Z1464,(R Z5462 u27 27),Z1464,Z1464⟩,⟨(R Z2451 u127 127),Z6358,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,(R Z7785 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),(R Z5084 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,(R Z5628 u117 117),Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u61 61),Z6524,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5091 u27 27),Z859,Z859⟩,⟨(R u36 Z1820 36),(R Z5638 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2818 126),Z6570,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4255 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5222 u93 93),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1997 7),Z5902,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6740,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4570,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1219,(R Z5348 u117 117),Z1219,Z1219⟩,⟨(R u107 Z2230 107),Z6100,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3412,(R Z7014 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z629,(R (R Z4962 u27 27) u117 117),Z629,Z629⟩,⟨(R u62 Z1504 62),(R (R Z5469 u27 27) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6374,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3661,Z7798,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z5120,Z904,Z904⟩,⟨Z1879,(R Z5738 u114 114),Z1879,Z1879⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6604,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z294,(R Z4300 u117 117),Z294,Z294⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5243 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6827 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4676 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6164 u52 52),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3458,Z7490,Z3458,Z3458⟩⟩,⟨⟨(R Z703 u94 94),(R Z4987 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5499 u27 27) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6416,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3733,(R Z7844 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4150,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z952,Z5170,Z952,Z952⟩,⟨Z1924,(R Z5784 u117 117),Z1924,Z1924⟩,⟨(R Z2928 u128 128),Z6644,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4344 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1106,(R Z5303 u117 117),Z1106,Z1106⟩,⟨Z2083,Z6012,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6872 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4914,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5413 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2336,Z6214,Z2336,Z2336⟩,⟨Z3534,Z7613,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5544 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z6457,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4196 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5195,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1971,(R Z5848 u117 117),Z1971,Z1971⟩,⟨(R u121 Z2953 121),(R Z6682 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4400 u93 93) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5325 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u46 46),Z6052,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3341,Z6896,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4938 u93 93),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 Z1412 28),(R (R Z5437 u27 27) u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2396,Z6272,Z2396,Z2396⟩,⟨Z3608,Z7700,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z808 80),Z5068,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1743,Z5600,Z1743,Z1743⟩,⟨Z2701,Z6500,Z2701,Z2701⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R (R Z5096 u27 27) u114 114),Z875,Z875⟩,⟨(R u36 Z1827 36),Z5644,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2827 63),Z6578,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z247,Z4269,Z247,Z247⟩,⟨Z1027,(R Z5228 u93 93),Z1027,Z1027⟩,⟨(R u71 Z2013 71),Z5926,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6767,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,Z5365,Z1223,Z1223⟩,⟨(R u107 Z2237 107),Z6120,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩,⟨⟨(R Z649 u93 93),(R Z4968 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 Z1513 62),(R Z5483 u27 27),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u80 Z2489 80),Z6384,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3668,Z7808,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u114 114),Z5138,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6614,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4313 u27 27) u93 93),Z298,Z298⟩,⟨Z1078,Z5270,Z1078,Z1078⟩,⟨Z2058,Z5982,Z2058,Z2058⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6849,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4693 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R Z5397 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2281 76),Z6180,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3500,(R Z7510 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z5008 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5506 u27 27),Z1606,Z1606⟩,⟨(R (R Z2583 u52 52) u54 54),Z6424,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4166 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,Z5176,Z967,Z967⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5824 u114 114) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z6652,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4350 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5308 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6022 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3318,(R Z6881 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4919,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1381,(R (R Z5421 u27 27) u93 93),Z1381,Z1381⟩,⟨Z2346,(R Z6226 u52 52),Z2346,Z2346⟩,⟨Z3550,(R Z7632 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5045 u114 114),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5560 u93 93) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6464,Z2646,Z2646⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z5201,Z999,Z999⟩,⟨Z1975,(R Z5855 u114 114),Z1975,Z1975⟩,⟨(R u121 Z2957 121),Z6692,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4408 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5333 u93 93),Z1193,Z1193⟩,⟨Z2177,Z6068,Z2177,Z2177⟩,⟨Z3355,Z6900,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),Z4945,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5441 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u63 Z2415 63),Z6284,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3613,(R Z7774 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z5073 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5610,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6508,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5102 u93 93),Z884,Z884⟩,⟨(R u36 Z1836 36),Z5650,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2836 63),Z6586,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z269,Z4276,Z269,Z269⟩,⟨Z1044,(R Z5232 u93 93),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z5954,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6795,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4634 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,(R Z5369 u117 117),Z1227,Z1227⟩,⟨(R u107 Z2241 107),Z6138,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3430,Z7328,Z3430,Z3430⟩⟩,⟨⟨Z657,(R (R Z4975 u93 93) u117 117),Z657,Z657⟩,⟨(R u62 Z1519 62),(R (R Z5488 u27 27) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2507,(R Z6394 u52 52),Z2507,Z2507⟩,⟨Z3677,(R Z7817 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4123,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5146,Z917,Z917⟩,⟨Z1899,(R Z5768 u114 114),Z1899,Z1899⟩,⟨Z2911,(R Z6622 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z305 7),(R Z4319 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1087,Z5287,Z1087,Z1087⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨(R u126 Z3204 126),Z6855,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4716 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1290 28),Z5401,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2306,Z6190,Z2306,Z2306⟩,⟨Z3506,(R Z7559 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5016,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5514 u93 93),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2625,Z6434,Z2625,Z2625⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4172,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5183 u117 117),Z971,Z971⟩,⟨Z1954,(R Z5832 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6660,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4358 u27 27),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5316 u27 27),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6029,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,Z6887,Z3322,Z3322⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4924,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1389 u92 92),(R (R Z5426 u27 27) u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2382 126),Z6244,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3581,Z7655,Z3581,Z3581⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5054,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6474,Z2658,Z2658⟩,Z3820⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4232 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1006,Z5206,Z1006,Z1006⟩,⟨(R u7 Z1984 7),(R Z5863 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6700,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4448 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1200,(R Z5337 u93 93),Z1200,Z1200⟩,⟨Z2187,Z6082,Z2187,Z2187⟩,⟨Z3375,Z6974,Z3375,Z3375⟩⟩,⟨⟨Z606,Z4949,Z606,Z606⟩,⟨Z1455,(R (R Z5458 u27 27) u114 114),Z1455,Z1455⟩,⟨(R u107 Z2434 107),Z6350,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3645,(R Z7780 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z5080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2731,Z6518,Z2731,Z2731⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R Z5112 u93 93),Z892,Z892⟩,⟨Z1871,(R Z5732 u114 114),Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6596 u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4291 u114 114),Z289,Z289⟩,⟨(R (R Z1070 u87 87) u93 93),Z5239,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2030,Z5962,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6810,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z450,(R Z4652 u114 114),Z450,Z450⟩,⟨(R Z1231 u87 87),(R Z5376 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u36 Z2256 36),Z6152,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3451,Z7384,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z679 80),Z4981,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1569 63),(R (R Z5494 u27 27) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2516 57),Z6404,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3708,(R Z7828 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4130 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u27 27),Z5155,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1920 u117 117),(R Z5777 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2920,Z6634,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z311 7),(R Z4332 u27 27),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1101 u54 54),Z5293,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2079 u100 100),Z6004,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3228 63),(R Z6861 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z486,Z4905,Z486,Z486⟩,⟨Z1305,(R Z5406 u114 114),Z1305,Z1305⟩,⟨(R (R Z2316 u46 46) u61 61),Z6202,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5518 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z6444 u52 52),Z2631,Z2631⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4182,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R Z5188 u117 117),Z976,Z976⟩,⟨Z1962,(R Z5843 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2949 121),Z6674,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4364 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5321 u27 27) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6036,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,Z6892,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4931 u114 114),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1393,(R Z5432 u27 27),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z6260,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3589,(R Z7671 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5063,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1723 36),(R Z5579 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2663,Z6484,Z2663,Z2663⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4244,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,(R Z5215 u27 27),Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z5874,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,Z6708,Z2965,Z2965⟩⟩,⟨⟨Z387,(R Z4540 u117 117),Z387,Z387⟩,⟨Z1205,Z5344,Z1205,Z1205⟩,⟨(R u107 Z2221 107),Z6090,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3385,Z6988,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4955 u27 27),Z621,Z621⟩,⟨(R Z1469 u61 61),(R Z5465 u27 27),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,Z6360,Z2454,Z2454⟩,⟨Z3653,Z7787,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z851 65),Z5085,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1805 107),Z5630,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6526 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41098 ok41098)
