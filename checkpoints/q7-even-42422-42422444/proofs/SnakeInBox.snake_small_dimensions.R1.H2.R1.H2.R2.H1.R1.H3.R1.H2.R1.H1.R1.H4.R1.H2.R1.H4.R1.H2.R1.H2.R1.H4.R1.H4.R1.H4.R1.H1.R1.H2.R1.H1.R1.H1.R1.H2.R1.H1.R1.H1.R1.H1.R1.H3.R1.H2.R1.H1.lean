import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7114358795) (lf 90117) (lf 90117)) (node (lf 810740302977712260) (lf 100062269538358) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7584096337) (lf 1103489670777962516) (lf 7584096337) (lf 7584096337)) (node (lf 1859763) (lf 7674728344649111994430) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 963853891597418520) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1080966172667314234) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1103500667102363686) (lf 66526426882073) (lf 66526426882073)) (lf 3178785)) (node (node (lf 46732801187861) (lf 1080962877890625588) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 8265105231896812109908) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 882780298318888968) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 981886983818403978) (lf 94566456524844) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7047094343) (lf 8456700004) (lf 7047094343) (lf 7047094343)) (node (lf 16108036264) (lf 972858889278324756) (lf 16108036264) (lf 16108036264)) (lf 131952670539783))) (node (node (node (lf 1204359) (lf 8456699915) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 8486466144289054965814) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430150867) (lf 138001460477974) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 8781560015069509140550) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 774704902110019612) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 112158239719488) (lf 3959857203) (lf 3959857203)) (node (lf 119311374647448) (lf 1130514569895690302) (lf 119311374647448) (lf 119311374647448)) (lf 3178801)) (node (node (lf 117110136283269) (lf 963886879764824148) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015844192430) (lf 116556286476372) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 8191327221019652587528) (lf 15504007363) (lf 15504007363)) (lf 3162479)) (node (node (lf 120956816408716) (lf 98962757910580) (lf 120956816408716) (lf 120956816408716)) (node (lf 12101532535097922191368) (lf 137997836353544) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13429734147099646853164) (lf 130849265942550) (lf 13429734147099646853164) (lf 13429734147099646853164)) (lf 98963160465419))) (node (node (node (lf 4630618117) (lf 8486313005409049673752) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 100063612059702) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 1130522264061280282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 1433745) (lf 837755299711893532) (lf 1433745) (lf 1433745)) (node (lf 134152566751380) (lf 123152013983808) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 1130534361507938372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162431)) (node (node (lf 48930482233367) (lf 11275272298) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 117656200872022) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 8781316788803793485836) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 53330676293657) (lf 8265105214304626065460) (lf 53330676293657) (lf 53330676293657)) (node (lf 981896882577490058) (lf 137998104707084) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16108085422) (lf 999917870841004054) (lf 16108085422) (lf 16108085422)) (lf 102261695397899))) (node (node (node (lf 581639) (lf 1080947480969347096) (lf 581639) (lf 581639)) (node (lf 368677) (lf 918836586618650682) (lf 368677) (lf 368677)) (node (lf 9076798002144061571270) (lf 138003608223776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 14026940553) (lf 1080949679992897564) (lf 14026940553) (lf 14026940553)) (node (lf 4362526773) (lf 954875277900152908) (lf 4362526773) (lf 4362526773)) (node (lf 69825498701915) (lf 1130534362313244752) (lf 69825498701915) (lf 69825498701915)) (lf 3375445)) (node (node (lf 14496768136) (lf 918828888695078956) (lf 14496768136) (lf 14496768136)) (node (lf 116561924366468) (lf 123152416669792) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076870068535266164902) (lf 7969885229540465754124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954846692946640920)) (node (node (lf 15235113123) (lf 1035926877456089140) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989720716) (lf 1130525561656688652) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811091) (lf 972885277557686304) (lf 811091) (lf 811091)) (lf 116557293060180)))) (node (node (node (node (lf 286731) (lf 8053882887) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 7822338321638029361206) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085556881) (lf 1103496267847827476) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 8781623061066245931070) (lf 2007221) (lf 2007221))) (node (node (lf 1400971) (lf 8855446045267516456984) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 8855473085556978401338) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 1130507971483648042) (lf 5973385241) (lf 5973385241)) (lf 3293473)) (node (node (lf 117108257235091) (lf 963870387090407478) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126002723126591642) (lf 963886876543598676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 855758700152094728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)) (node (node (lf 18143888236565) (lf 7527091336166825705524) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047012361) (lf 126452293894246) (lf 7047012361) (lf 7047012361)) (node (lf 61030076604459) (lf 8191237155624174780436) (lf 61030076604459) (lf 61030076604459)) (lf 837764098019508268))) (node (node (node (lf 1335435) (lf 92369177804824) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447494) (lf 981884782781349942) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14698602707) (lf 134704670638102) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 8781587036667273412678) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 810733701947621404) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 116555346772032) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1103509464806129726) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 7822230220957885309060) (lf 116559507865684) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015844192430) (lf 981902374564741206) (lf 105015844192430) (lf 105015844192430)) (node (lf 6778806341) (lf 666609712812425228) (lf 6778806341) (lf 6778806341)) (lf 3359091)) (node (node (lf 2214846487) (lf 7822338320538517733428) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 1130511267736879112) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 891817184522125334) (lf 62129856929871) (lf 62129856929871)) (lf 954863185621057590))) (node (node (node (lf 11074084997) (lf 819738699360550936) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 963872580610555962) (lf 102816082665643) (lf 102816082665643)) (node (lf 9003002018649834291348) (lf 134701314785312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 1187857) (lf 85769021030428) (lf 1187857) (lf 1187857)) (node (lf 4228309031) (lf 7114358848) (lf 4228309031) (lf 4228309031)) (node (lf 14832853205) (lf 1130522267014070342) (lf 14832853205) (lf 14832853205)) (lf 3350935)) (node (node (lf 18143619751945) (lf 6863008545114027376684) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161633475) (lf 119853881786458) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 6272586616372495335436) (lf 131407277777063) (lf 131407277777063)) (lf 3408255)) (node (node (lf 87046201075363972919787536) (lf 963869284357554228) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 137998104789004) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 855768595756744730) (lf 7584211049) (lf 7584211049)) (lf 9060515904))) (node (node (node (lf 1122313) (lf 8855355973274968883224) (lf 1122313) (lf 1122313)) (node (lf 11611226252) (lf 963872581550260282) (lf 11611226252) (lf 11611226252)) (node (lf 1108007568621101254) (lf 1130494776941264932) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211543)) (node (node (lf 1812111379) (lf 1035913684658733084) (lf 1812111379) (lf 1812111379)) (node (lf 8120623129) (lf 1035940071327170636) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451407) (lf 1130534362850115672) (lf 69825364451407) (lf 69825364451407)) (lf 3490133)) (node (node (lf 50031738740763) (lf 954857685714108460) (lf 50031738740763) (lf 50031738740763)) (node (lf 6912925767) (lf 1080987063388291168) (lf 6912925767) (lf 6912925767)) (node (lf 66527500755045) (lf 8191327223218675843084) (lf 66527500755045) (lf 66527500755045)) (lf 810733703893778460)) (node (node (lf 55528894341157) (lf 98964503085108) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1130534357749841932) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 972886377069330464) (lf 2056437) (lf 2056437)) (lf 116557293224020)))) (node (node (node (node (lf 548899) (lf 126452897874022) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 918834387595395126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329734800) (lf 1103512760522489876) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147479) (lf 7969903274725300846660) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 1080947480969642008) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260774) (lf 102262635315258) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769369) (lf 1130517867088445482) (lf 66526963769369) (lf 66526963769369)) (lf 3227943)) (node (node (lf 86321931657349) (lf 112161460944960) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956087) (lf 1008922873220038740) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 972852292208558088) (lf 123710025179345) (lf 123710025179345)) (lf 3457381)) (node (node (lf 1279039888305635348) (lf 819754096684089396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7047159877) (lf 131949852033136) (lf 7047159877) (lf 7047159877)) (node (lf 876621) (lf 8191291198819703324692) (lf 876621) (lf 876621)) (lf 94567328989228))) (node (node (node (lf 1597603) (lf 92369178099736) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 1035927976699265078) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698569875) (lf 137999044313114) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 8781650087062056714310) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 253963) (lf 7527091322972686172188) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 1008923970718318656) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130514570298343492) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227961)) (node (node (lf 84023517546408279848181766) (lf 117659019329622) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532513) (lf 117654858530902) (lf 532513) (lf 532513)) (node (lf 13134550210374361710628) (lf 7010429357724455305228) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3252619)) (node (node (lf 4228112411) (lf 918833288083767348) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 1130522262853320712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 891820483057057814) (lf 61030076833871) (lf 61030076833871)) (lf 100064887128118))) (node (node (node (lf 11074183301) (lf 837753097870065688) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 1035930175722225722) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 103367511432038939215151174) (lf 138001460477984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 2214731785) (lf 954848889621086236) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841255) (lf 126450951569472) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 1130517869235929162) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 48930482233353) (lf 819749698637578284) (lf 48930482233353) (lf 48930482233353)) (node (lf 5704884293) (lf 8855473103149164445786) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 7674539165976971395084) (lf 127008828350631) (lf 127008828350631)) (lf 9060565003)) (node (node (lf 2886000675) (lf 1008905279289163828) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1130496974353940492) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161873) (lf 7969930273233320935450) (lf 7584161873) (lf 7584161873)) (lf 9060565056))) (node (node (node (lf 92919001391241) (lf 954846690597830680) (lf 92919001391241) (lf 92919001391241)) (node (lf 385067) (lf 981886980462428218) (lf 385067) (lf 385067)) (node (lf 5973401685) (lf 1130525563267301412) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 14161191059) (lf 1080949680932519964) (lf 14161191059) (lf 14161191059)) (node (lf 8120705049) (lf 8855473095452583051340) (lf 8120705049) (lf 8120705049)) (node (lf 105785658223678075989245982) (lf 1103512766159634536) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424599)) (node (node (lf 85232590957989897477251082) (lf 981879283478380588) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 126457193447558) (lf 1080990361923141732) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121032807) (lf 765693303332192276) (lf 8121032807) (lf 8121032807)) (lf 85769020735499)) (node (node (lf 99517145063587) (lf 7527109351664846848054) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989319) (lf 134700106776596) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 1071971067906097184) (lf 2056439) (lf 2056439)) (lf 117656804851798)))) (node (node (node (node (lf 1204357) (lf 9060679786) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 954863183674900534) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107603027) (lf 16844587030) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 8191327254005001420868) (lf 8523800631) (lf 8523800631))) (node (node (lf 112710479126669) (lf 92369446240284) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161132335120) (lf 954875276826345536) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 123709622509721) (lf 1130534359763107882) (lf 123709622509721) (lf 123709622509721)) (lf 3162411)) (node (node (lf 117108257235077) (lf 11275157568) (lf 117108257235077) (lf 117108257235077)) (node (lf 96114251527134608856891422) (lf 116556286427220) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123709958062288) (lf 7305766411889671651336) (lf 123709958062288) (lf 123709958062288)) (lf 3457383)) (node (node (lf 86322065875085) (lf 954862082686713908) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352457) (lf 1130484879457419272) (lf 5973352457) (lf 5973352457)) (node (lf 925741) (lf 104457765650454) (lf 925741) (lf 925741)) (lf 954862086109429812))) (node (node (node (lf 1409359877) (lf 774702706844860440) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 100064014663734) (lf 127554691580040) (lf 127554691580040)) (node (lf 1531272257522401300) (lf 1130511268944838682) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 8560289168072744091736) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 837755296893321244) (lf 647215) (lf 647215)) (node (lf 3557187605) (lf 1008926169741606976) (lf 3557187605) (lf 3557187605)) (node (lf 122610245001371) (lf 1130522266879852612) (lf 122610245001371) (lf 122610245001371)) (lf 3391803)) (node (node (lf 13745439023113) (lf 126455112319076) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 1035945570093285462) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 7674512144379207122956) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 6375858207) (lf 954862084163272756) (lf 6375858207) (lf 6375858207)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 972886377069330454) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 918836583665713159))) (node (node (node (lf 1105927) (lf 981868287690801176) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 102263037624378) (lf 3020251173) (lf 3020251173)) (node (lf 135804653084887) (lf 138002265882656) (lf 135804653084887) (lf 135804653084887)) (lf 3162383)) (node (node (lf 5436088337) (lf 1008892085149630492) (lf 5436088337) (lf 5436088337)) (node (lf 135252682399922) (lf 8053932096) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832738461) (lf 1130534361910591562) (lf 14832738461) (lf 14832738461)) (lf 3457353)) (node (node (lf 10268868744) (lf 94564711399468) (lf 10268868744) (lf 10268868744)) (node (lf 117111747289221) (lf 119855224012890) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394310) (lf 855760899175350284) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 92369178419224)) (node (node (lf 11476983971) (lf 98963160858676) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1130514566540247052) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175186128) (lf 972881979022753824) (lf 16175186128) (lf 16175186128)) (lf 8053587979))) (node (node (node (lf 756688309476966532) (lf 8043744270026546003992) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154468903) (lf 1008908578226700346) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1130511269750145062) (lf 66526963769431) (lf 66526963769431)) (lf 3375389)) (node (node (lf 1220629) (lf 94569275146284) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 112158239965260) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212570) (lf 666607513789169672) (lf 15034212570) (lf 15034212570)) (lf 3440987)) (node (node (lf 120409073885339) (lf 1035922479141126188) (lf 120409073885339) (lf 120409073885339)) (node (lf 5973270597) (lf 8053932132) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 7010456383720266088468) (lf 8121098345) (lf 8121098345)) (lf 102265856778298)) (node (node (lf 99517145063557) (lf 837769594302578742) (lf 99517145063557) (lf 99517145063557)) (node (lf 6510223439) (lf 1130494775867523092) (lf 6510223439) (lf 6510223439)) (node (lf 2056419) (lf 7969849215037097885734) (lf 2056419) (lf 2056419)) (lf 123154362876000))))) (node (node (node (node (node (lf 155653) (lf 9329000548) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 100062672191542) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6510223377) (lf 1103490770289606676) (lf 6510223377) (lf 6510223377)) (node (lf 1728691) (lf 8560172060188781084734) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 8265123213309972791320) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 102262635266106) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 1130522264866586662) (lf 6510288981) (lf 6510288981)) (lf 3211553)) (node (node (lf 83417800140907063963435012) (lf 98967321772084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 963886875201421396) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 891787497707847688) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 1080958476085968940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436399625) (lf 126451891126374) (lf 5436399625) (lf 5436399625)) (node (lf 7449960547) (lf 999880487445200916) (lf 7449960547) (lf 7449960547)) (lf 131952670539787))) (node (node (node (lf 1335431) (lf 756690509505986584) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 963870382929657910) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698586323) (lf 138001997414422) (lf 14698586323) (lf 14698586323)) (node (lf 135805122822326) (lf 7969930297422576746566) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 112711552966797) (lf 774704904928591900) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 963886874261880896) (lf 3959873587) (lf 3959873587)) (node (lf 123159866687640) (lf 1130517868430622782) (lf 123159866687640) (lf 123159866687640)) (lf 3211569)) (node (node (lf 6641530511650192507012) (lf 1008922876038611028) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819316918) (lf 116556689129556) (lf 12819316918) (lf 12819316918)) (node (lf 15504007331) (lf 8560262102494514708488) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 1035926877187342388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101532535098593280008) (lf 1130494775062216712) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 972868784883023894) (lf 1957999) (lf 1957999)) (lf 98965107179572))) (node (node (node (lf 2483200005) (lf 810731502924365848) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 100064014712886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 1130531060154433562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3318163)) (node (node (lf 1433739) (lf 837755301054070812) (lf 1433739) (lf 1433739)) (node (lf 1098977826827436180) (lf 123152416636992) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 1130514570432561222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244351)) (node (node (lf 1677910025) (lf 131952670605424) (lf 1677910025) (lf 1677910025)) (node (lf 13624729795) (lf 8855446081551400173658) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 891789696731103244) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 963869283015376948) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119860392116362) (lf 1103466580496564236) (lf 119860392116362) (lf 119860392116362)) (node (lf 131957436235950) (lf 1044953867785797654) (lf 131957436235950) (lf 131957436235950)) (lf 102263642062906))) (node (node (node (lf 1122439) (lf 83571339952152) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 918836587021303866) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962176198) (lf 134705744511008) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326223)) (node (node (lf 114358941221000) (lf 85769960849436) (lf 114358941221000) (lf 114358941221000)) (node (lf 8120623157) (lf 8486457149184428113996) (lf 8120623157) (lf 8120623157)) (node (lf 53332690001999) (lf 1103503968992739416) (lf 53332690001999) (lf 53332690001999)) (lf 3391829)) (node (node (lf 1269787) (lf 918828889097732140) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1080987063388242016) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8781541968785162420236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83571944226840)) (node (node (lf 8338730055520019054755) (lf 1035926878798266420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1103509461450686476) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 999906875724562464) (lf 679987) (lf 679987)) (lf 1035944471588290644)))) (node (node (node (node (lf 548875) (lf 9060679780) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 918834386253217846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132505178579089) (lf 1103500665894404116) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 7674737355146901635140) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 1008889887468552216) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1035930176930496570) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1130511270018580522) (lf 66526426865689) (lf 66526426865689)) (lf 3178789)) (node (node (lf 99516339626131) (lf 100066833236022) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 1008922871475208276) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 882780298318970888) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490145)) (node (node (lf 18143888236557) (lf 8264961099116549947444) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973352517) (lf 131949449314410) (lf 5973352517) (lf 5973352517)) (node (lf 13355938164155175485482) (lf 7674737328758622568468) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94562295316487))) (node (node (node (lf 1597579) (lf 918826693161484312) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1008906378800791606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 138003205521430) (lf 14430134467) (lf 14430134467)) (node (lf 2056413) (lf 8191327255104513048646) (lf 2056413) (lf 2056413))) (node (node (lf 7527046286980976582794) (lf 810733703289798684) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 1080980466318344256) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130531062570352702) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391797)) (node (node (lf 84022336846697872777953286) (lf 981902377785966678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532543) (lf 981902374967394390) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 6051198665889813790732) (lf 7047258181) (lf 7047258181)) (lf 3391859)) (node (node (lf 4228128799) (lf 918833286741590068) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 1130512367248523272) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 936853181466918934) (lf 69826572574823) (lf 69826572574823)) (lf 100064618643510))) (node (node (node (lf 13221568645) (lf 819738701776470040) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 981886979388473402) (lf 102815948431523) (lf 102815948431523)) (node (lf 1761367) (lf 137999849668640) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 1140957193) (lf 1080949679992602652) (lf 1140957193) (lf 1140957193)) (node (lf 4228309015) (lf 131948912345152) (lf 4228309015) (lf 4228309015)) (node (lf 14832853197) (lf 1130525565549002822) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 2214797333) (lf 819749694476828716) (lf 2214797333) (lf 2214797333)) (node (lf 15235375299) (lf 1080983764853358682) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 7010456379322219577356) (lf 135805324288167) (lf 135805324288167)) (lf 3441023)) (node (node (lf 1335331) (lf 981883681524891700) (lf 1335331) (lf 1335331)) (node (lf 5436448781) (lf 1130493675819008012) (lf 5436448781) (lf 5436448781)) (node (lf 925807) (lf 7969876230037792391194) (lf 925807) (lf 925807)) (lf 6711410699))) (node (node (node (lf 9739988966106397196292) (lf 918817894920978456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 963872583295090746) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568553951430) (lf 1130496975964553252) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227927)) (node (node (lf 1812127763) (lf 1080949679992946716) (lf 1812127763) (lf 1812127763)) (node (lf 4362510361) (lf 112157300392012) (lf 4362510361) (lf 4362510361)) (node (lf 69825364418591) (lf 1103509466953613406) (lf 69825364418591) (lf 69825364418591)) (lf 3539285)) (node (node (lf 50031738707987) (lf 954857686116761644) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217821735768159698950) (lf 123153356243040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 8560262104693537964044) (lf 7047274597) (lf 7047274597)) (lf 819740903148535836)) (node (node (lf 55528894275589) (lf 1080962875072053300) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 134700106694676) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1044943972181000224) (lf 2007267) (lf 2007267)) (lf 117656804687958)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897923174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707747) (lf 918834387998048310) (lf 100616656707747) (lf 100616656707747)) (node (lf 131955422757008) (lf 1130534358286712852) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147447) (lf 7969930296323065118788) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 83570937593880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583834157) (lf 102263037968442) (lf 7583834157) (lf 7583834157)) (node (lf 8120901657) (lf 1130522265135022122) (lf 8120901657) (lf 8120901657)) (lf 3260711)) (node (node (lf 99516339658901) (lf 117659019165760) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576148511) (lf 1035944469373681748) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890961617) (lf 1044909887320227848) (lf 123709890961617) (lf 123709890961617)) (lf 3506533)) (node (node (lf 1279039888305635340) (lf 837768493448773684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5973254153) (lf 1103458883646619656) (lf 5973254153) (lf 5973254153)) (node (lf 876589) (lf 8781587009179482718228) (lf 876589) (lf 876589)) (lf 94567060668460))) (node (node (node (lf 7158066364012550996100) (lf 92369178148888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 100062672486454) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933972254741) (lf 1130494776270176282) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 8191327260602071187536) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 647179) (lf 819740900799725596) (lf 647179) (lf 647179)) (node (lf 12550824099) (lf 117654455763008) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 1103496271069052996) (lf 122610379350171) (lf 122610379350171)) (lf 3277113)) (node (node (lf 84023517546408279781031942) (lf 117659019444310) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 1080981565830103126) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 6375596059) (lf 7896161325630509187124) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 936856480001851414) (lf 69826438324303) (lf 69826438324303)) (lf 1080963975187660854))) (node (node (node (lf 13221666949) (lf 837753102030815256) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 102261695447098) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 103367511405016791359471638) (lf 134703328296992) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149)) (node (node (lf 139273) (lf 954848890023739420) (lf 139273) (lf 139273)) (node (lf 135802505322663) (lf 126451891093568) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 1130522267282505802) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 5972959257) (lf 837764092986343468) (lf 5972959257) (lf 5972959257)) (node (lf 6778626117) (lf 1035947769519194202) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941351) (lf 8191048000041778364428) (lf 135805726941351) (lf 135805726941351)) (lf 702645113813434392)) (node (node (lf 11208532131) (lf 1008905279691817012) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 1103486371706159116) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074449) (lf 8191327230915257237530) (lf 132507192074449) (lf 132507192074449)) (lf 9329000512))) (node (node (node (lf 6198790635083801870468) (lf 954846691000483864) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 385063) (lf 8855419042361449857082) (lf 385063) (lf 385063)) (node (lf 66526426882133) (lf 1130534359360454692) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 12013756563) (lf 94569274802220) (lf 12013756563) (lf 12013756563)) (node (lf 1405158271735988248) (lf 1035940072535146572) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123710025195735) (lf 1130534363923857512) (lf 123710025195735) (lf 123710025195735)) (lf 3490135)) (node (node (lf 85232590957989897410068490) (lf 981879283881033772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126458200121478) (lf 126451891093604) (lf 126458200121478) (lf 126458200121478)) (node (lf 66528037642341) (lf 891794094777614356) (lf 66528037642341) (lf 66528037642341)) (lf 85770967646236)) (node (node (lf 99517413499043) (lf 8043618185729653817398) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731143) (lf 137998641659924) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1044953867785797664) (lf 2023651) (lf 2023651)) (lf 119856096428122)))) (node (node (node (node (lf 1335429) (lf 9329115242) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 954863184614424630) (lf 127005875314855) (lf 127005875314855)) (node (lf 5704933443) (lf 137999715434518) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 8560262135479863541828) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 954855490448949276) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155863667130384) (lf 112156897542208) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 123709622493337) (lf 1103489673596534846) (lf 123709622493337) (lf 123709622493337)) (lf 3195179)) (node (node (lf 117110136316053) (lf 11275321408) (lf 117110136316053) (lf 117110136316053)) (node (lf 96114251527134608856825886) (lf 116556689080404) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709823844560) (lf 7674701293364533772296) (lf 123709823844560) (lf 123709823844560)) (lf 3441003)) (node (node (lf 121506572230805) (lf 963869282075672628) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047094281) (lf 137997836271624) (lf 7047094281) (lf 7047094281)) (node (lf 827469) (lf 107756703186966) (lf 827469) (lf 827469)) (lf 98965107015732))) (node (node (node (lf 2483101701) (lf 7527082313574408159256) (lf 2483101701) (lf 2483101701)) (node (lf 127554691563656) (lf 1035927976967716918) (lf 127554691563656) (lf 127554691563656)) (node (lf 117112149942421) (lf 1130512368456482842) (lf 117112149942421) (lf 117112149942421)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 7527109337371195686940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 119853479051328) (lf 3557072917) (lf 3557072917)) (node (lf 120410684874907) (lf 1103503967650562116) (lf 120410684874907) (lf 120410684874907)) (lf 3473723)) (node (node (lf 1677910037) (lf 131952670539876) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 1035945570495938646) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 35736342732825) (lf 8855392017465150701620) (lf 35736342732825) (lf 35736342732825)) (node (lf 981896882577490058) (lf 1103463281961631756) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192058031) (lf 1071965570347876374) (lf 132507192058031) (lf 132507192058031)) (lf 981886979388424199))) (node (node (node (lf 73735) (lf 83569595121688) (lf 73735) (lf 73735)) (node (lf 3020251149) (lf 8043699252721969889338) (lf 3020251149) (lf 3020251149)) (node (lf 135804250415303) (lf 138002668584992) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 663569) (lf 1008892085552283676) (lf 663569) (lf 663569)) (node (lf 135252212596902) (lf 8456585280) (lf 135252212596902) (lf 135252212596902)) (node (lf 8265136760400524181660) (lf 1103500669920936016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195211)) (node (node (lf 118757524668552) (lf 1035922479140831276) (lf 118757524668552) (lf 118757524668552)) (node (lf 116561924366530) (lf 1080983765792981082) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076870068535266394278) (lf 7305793435686459179020) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 774702707851493400)) (node (node (lf 12013854883) (lf 1080962874132430900) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989769924) (lf 1130517865075179532) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507124957392) (lf 1044939574134423584) (lf 132507124957392) (lf 132507124957392)) (lf 8456241163))) (node (node (node (lf 756688309946753158) (lf 8265105198911463276568) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4228243499) (lf 1008908579568877626) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 29139004497941) (lf 98967321313332) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629402) (lf 1080976068808933452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15034212566) (lf 6272559592575707807752) (lf 15034212566) (lf 15034212566)) (lf 3473755)) (node (node (lf 120409073868947) (lf 94565114347564) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047012421) (lf 8456585316) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 765693303332274196) (lf 132506789404841) (lf 132506789404841)) (lf 11274813451)) (node (node (lf 99517413499013) (lf 918834384642506806) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192783) (lf 1130496974890811412) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 8560262118987189125158) (lf 2056403) (lf 2056403)) (lf 126452897726564))))) (node (node (node (node (node (lf 286725) (lf 131950455947364) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 100063611715638) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1130512368053829652) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 7674737351848366751806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 981868290106933272) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 102263037919290) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1130525563401519142) (lf 66526963769429) (lf 66526963769429)) (lf 3244321)) (node (node (lf 86321931657363) (lf 100066832941110) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126004372998078634) (lf 963886875604074580) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 936823494652641288) (lf 53332689952801) (lf 53332689952801)) (lf 3375457)) (node (node (lf 981886983751221386) (lf 94566053920812) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047159879) (lf 126452293779558) (lf 7047159879) (lf 7047159879)) (node (lf 7449960523) (lf 7969759133148945661972) (lf 7449960523) (lf 7449960523)) (lf 11275395192))) (node (node (node (lf 1597575) (lf 702645111464624152) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 981884781036519478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916739) (lf 138002265882646) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264484952) (lf 8191291226307494019142) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6346382602072256233604) (lf 6862999529118679597084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 1008922871206674496) (lf 12282405043) (lf 12282405043)) (node (lf 123159866671256) (lf 1130522266477199422) (lf 123159866671256) (lf 123159866671256)) (lf 3244337)) (node (node (lf 7822122132367603810436) (lf 116559507652692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819316910) (lf 116556689244244) (lf 12819316910) (lf 12819316910)) (node (lf 126459072495778) (lf 666609712141336588) (lf 126459072495778) (lf 126459072495778)) (lf 3309935)) (node (node (lf 120956816359564) (lf 98963160563764) (lf 120956816359564) (lf 120956816359564)) (node (lf 1663051) (lf 1130496974085505032) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 972870983906312214) (lf 62129856929895) (lf 62129856929895)) (lf 98964502642699))) (node (node (node (lf 9463472261) (lf 8855247886883911794712) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 100064014827574) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 1130534358689366042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3514795)) (node (node (lf 1433735) (lf 981870486714056732) (lf 1433735) (lf 1433735)) (node (lf 134152566636692) (lf 123153356161088) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956382669815962) (lf 1130517868967493702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277119)) (node (node (lf 48929945346057) (lf 810742497637990444) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 1008926171352268890) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 972854491231731724) (lf 128108608643239) (lf 128108608643239)) (lf 3359103)) (node (node (lf 87046200935750735069642768) (lf 8486466143189543338036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 1130488178260787212) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 1071975465952673814) (lf 16040902830) (lf 16040902830)) (lf 119856096297024))) (node (node (node (lf 1368199) (lf 8265060162915189489688) (lf 1368199) (lf 1368199)) (node (lf 95119165653132) (lf 954865382295502906) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568621101266) (lf 138004279394336) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3195157)) (node (node (lf 1204243) (lf 85770363502620) (lf 1204243) (lf 1204243)) (node (lf 4362526745) (lf 963882478497087564) (lf 4362526745) (lf 4362526745)) (node (lf 69825498701911) (lf 1130525566756962392) (lf 69825498701911) (lf 69825498701911)) (lf 3424597)) (node (node (lf 50029859676187) (lf 8855355984270085161004) (lf 50029859676187) (lf 50029859676187)) (node (lf 5839118407) (lf 123153356193888) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 7969930265536739541004) (lf 1908841) (lf 1908841)) (lf 1035911486507892760)) (node (node (lf 1351717) (lf 1080962874132480052) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1130531059214909452) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 1044942872669356064) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557293109332)))) (node (node (node (node (lf 286739) (lf 8053882891) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 918834386655871030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353681) (lf 1103503964429336596) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 7969885260326791331908) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 1008889887871205400) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1035930177333149754) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 1130512369530224682) (lf 8120967257) (lf 8120967257)) (lf 3162407)) (node (node (lf 117108525670547) (lf 100066833285174) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1008922871877861460) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 891787497707929608) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 15944730714125) (lf 819754094939258932) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047094341) (lf 131949851967594) (lf 7047094341) (lf 7047094341)) (node (lf 925803) (lf 8781541973183208931348) (lf 925803) (lf 925803)) (lf 954857688062918700))) (node (node (node (lf 1335443) (lf 963862689435271192) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1008906379203444790) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 138003608223766) (lf 14430134419) (lf 14430134419)) (node (lf 16779215068) (lf 8560262136579375169606) (lf 16779215068) (lf 16779215068))) (node (node (lf 7527046286980775231620) (lf 6863008536317934354460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 116556286296128) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1130534361105285182) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424565)) (node (node (lf 84023517438318590189256710) (lf 1008923975550238806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592289) (lf 1008923972329013334) (lf 4362592289) (lf 4362592289)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789)) (lf 3424627)) (node (node (lf 6375612447) (lf 918833287144243252) (lf 6375612447) (lf 6375612447)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 972881979022753814) (lf 69826572574799) (lf 69826572574799)) (lf 100064887078966))) (node (node (node (lf 10000375941) (lf 819738702179123224) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 1008908577555349562) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 138000118136864) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 2214731789) (lf 85770363207708) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 8053882944) (lf 3691307031) (lf 3691307031)) (node (lf 14832853149) (lf 1130531063107223622) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 1677893641) (lf 819749696892747820) (lf 1677893641) (lf 1677893641)) (node (lf 8338874188302428700867) (lf 119854821310554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 7231817308207136849932) (lf 128108608413863) (lf 128108608413863)) (lf 3506559)) (node (node (lf 2617548835) (lf 981883681927544884) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1103473177566429196) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211049) (lf 7674737332057157451802) (lf 7584211049) (lf 7584211049)) (lf 9328951360))) (node (node (node (lf 92918464454789) (lf 7896161310237346398232) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611177100) (lf 8265123232001670463546) (lf 11611177100) (lf 11611177100)) (node (lf 1777753) (lf 1130507971080994852) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 10403094675) (lf 85769960898588) (lf 10403094675) (lf 10403094675)) (node (lf 8120705077) (lf 1080976068271964236) (lf 8120705077) (lf 8120705077)) (node (lf 105784551419033653416149022) (lf 1130531064717836382) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 85231410240267290920763402) (lf 963864884968865836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 123153758896224) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 8781623033578455236620) (lf 66528037642343) (lf 66528037642343)) (lf 85766202163207)) (node (node (lf 10773348923200854310916) (lf 98964503199796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989323) (lf 137998641578004) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1071965570347876384) (lf 2007251) (lf 2007251)) (lf 1035945571099918422)))) (node (node (node (node (lf 1106053) (lf 131950455947370) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 8265096208204882935862) (lf 127004935774371) (lf 127004935774371)) (node (lf 131956429430928) (lf 137999044263958) (lf 131956429430928) (lf 131956429430928)) (node (lf 8523800679) (lf 8191291225207982391364) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017453136398098442) (lf 83570937643032) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1369129474180087824) (lf 1080966173606936634) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 123709622509781) (lf 1130525563669954602) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 117108525703317) (lf 123156577386560) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216705591) (lf 116555346903124) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095064) (lf 7010510420318724866056) (lf 123709958095064) (lf 123709958095064)) (lf 3359079)) (node (node (lf 1279038238836817932) (lf 837768493851426868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7046995977) (lf 1130480481410842632) (lf 7046995977) (lf 7046995977)) (node (lf 925797) (lf 8191327227616722354196) (lf 925797) (lf 925797)) (lf 819754097288069172))) (node (node (node (lf 1089541) (lf 92369178312728) (lf 1089541) (lf 1089541)) (node (lf 92919873962120) (lf 1080963973644058678) (lf 92919873962120) (lf 92919873962120)) (node (lf 1531272257522516036) (lf 1130496975293464602) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563509310) (lf 8560262142076933308496) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 385055) (lf 819740901202378780) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 1035945568885194816) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 1130517868833275972) (lf 121510733373595) (lf 121510733373595)) (lf 3309881)) (node (node (lf 1253401) (lf 117659019493462) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 117655798054998) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 7305577262904345001996) (lf 61029942616135) (lf 61029942616135)) (lf 3408249)) (node (node (lf 4228112407) (lf 8265096207105371308084) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385855918090) (lf 1103509461182251016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291503) (lf 972885277557686294) (lf 69826438291503) (lf 69826438291503)) (lf 100064618807350))) (node (node (node (lf 13221798021) (lf 918817891968090136) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 1080966172667019322) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748167) (lf 138001863180320) (lf 119311441748167) (lf 119311441748167)) (lf 3244301)) (node (node (lf 5435957257) (lf 954848890963263516) (lf 5435957257) (lf 5435957257)) (node (lf 104465887019174) (lf 126452293746752) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832804045) (lf 1130525565817438282) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 5972893705) (lf 8043618180232095678508) (lf 5972893705) (lf 5972893705)) (node (lf 6778691653) (lf 1080983764853407834) (lf 6778691653) (lf 6778691653)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191)) (lf 702645114081869848)) (node (node (lf 11476967587) (lf 1008905280631341108) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130507969470382092) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124957392) (lf 882809985133166624) (lf 132507124957392) (lf 132507124957392)) (lf 131948912050183))) (node (node (node (lf 684626317392527492) (lf 8855392002071987912728) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 516143) (lf 981886981804605498) (lf 516143) (lf 516143)) (node (lf 48934106603545) (lf 1130496976098770982) (lf 48934106603545) (lf 48934106603545)) (lf 3244315)) (node (node (lf 14161240211) (lf 1008900885806055468) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732671000) (lf 1035940072937799756) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 123160269373654) (lf 5460866824533992112136) (lf 123160269373654) (lf 123160269373654)) (lf 3359067)) (node (node (lf 102814874558611) (lf 1008900881242652716) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035945575395639430) (lf 126452293746788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161893) (lf 1071938082556788756) (lf 7584161893) (lf 7584161893)) (lf 85771236081692)) (node (node (lf 99517413531813) (lf 837769592960401462) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449862223) (lf 1130493676355878932) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7231979452087373643814) (lf 2023635) (lf 2023635)) (lf 119855828107354)))) (node (node (node (node (lf 1597573) (lf 8456585227) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 8265105215404137693238) (lf 127005338427555) (lf 127005338427555)) (node (lf 5704933395) (lf 137999849668630) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 8781623064364780814404) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 92369446535196) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155863667114000) (lf 112157300195392) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 123159866687700) (lf 1130511271360757822) (lf 123159866687700) (lf 123159866687700)) (lf 3244331)) (node (node (lf 99516339626117) (lf 112161461141580) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251522628260181950494) (lf 1035944470581657684) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 7969849198544423469064) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 86321998758028) (lf 981883680853590068) (lf 86321998758028) (lf 86321998758028)) (node (lf 7047159817) (lf 1130488177992351752) (lf 7047159817) (lf 7047159817)) (node (lf 827437) (lf 108856349032470) (lf 827437) (lf 827437)) (lf 98962757812235))) (node (node (node (lf 4630585349) (lf 7822230218754297856024) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 1035927978309894198) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 1130514567479771162) (lf 121510599237781) (lf 121510599237781)) (lf 3252619)) (node (node (lf 1187979) (lf 8043618171436002656284) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 119853881704512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675210) (lf 1130525565414785092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506491)) (node (node (lf 18143619768329) (lf 11275272292) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 117655798104150) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 8191020978444014092300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506553)) (node (node (lf 53328528777241) (lf 954862085102796852) (lf 53328528777241) (lf 53328528777241)) (node (lf 112163810721930) (lf 1130484879725854732) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085478) (lf 972891874627551254) (lf 16108085478) (lf 16108085478)) (lf 981886982677020730))) (node (node (node (lf 188423) (lf 1035911484024553496) (lf 188423) (lf 188423)) (node (lf 368683) (lf 918836585679126586) (lf 368683) (lf 368683)) (node (lf 122609976631495) (lf 134704670638112) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 9731940489) (lf 1035913683048103964) (lf 9731940489) (lf 9731940489)) (node (lf 135252682399910) (lf 131949851967552) (lf 135252682399910) (lf 135252682399910)) (node (lf 1826911) (lf 1130522267685158992) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 14496768148) (lf 94565114052652) (lf 14496768148) (lf 14496768148)) (node (lf 112163408068740) (lf 119855224127578) (lf 112163408068740) (lf 112163408068740)) (node (lf 8781695141208057757862) (lf 7969876222341210996748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 810731504870522904)) (node (node (lf 15235080355) (lf 98964100382772) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769868) (lf 1103500665357533196) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175136976) (lf 891820483057057824) (lf 16175136976) (lf 16175136976)) (lf 112158239719431))) (node (node (node (lf 106507) (lf 8855401009271242670104) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 1035930175722520634) (lf 7449468971) (lf 7449468971)) (node (lf 8120901719) (lf 1130514568285077542) (lf 8120901719) (lf 8120901719)) (lf 3440925)) (node (node (lf 46731190542357) (lf 98967321608244) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814563866) (lf 1080976069211586636) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967062742) (lf 74768938352648) (lf 14967062742) (lf 14967062742)) (lf 3490139)) (node (node (lf 837755303000948874) (lf 1080958476085919788) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294601) (lf 131949449314404) (lf 4765294601) (lf 4765294601)) (node (lf 16108036326) (lf 855765297221861396) (lf 16108036326) (lf 16108036326)) (lf 116559507939412)) (node (node (lf 6641602578041397330052) (lf 981884780365217846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6510223437) (lf 1103486372243030036) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 8781541985277836836906) (lf 2056371) (lf 2056371)) (lf 126450683117579))))) (node (node (node (node (node (lf 155659) (lf 131948912345099) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 100064014368822) (lf 30239724199971) (lf 30239724199971)) (node (lf 132506252353741) (lf 1130514567077117972) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 8191327250706466537534) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 1008889886529028120) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1035930175990972474) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 1130534359494672422) (lf 8120901717) (lf 8120901717)) (lf 3277089)) (node (node (lf 99516071190675) (lf 918834390816620598) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 8855401042256591503444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287299617) (lf 972852292208476168) (lf 53332287299617) (lf 53332287299617)) (lf 3408225)) (node (node (lf 1286173) (lf 94566456573996) (lf 1286173) (lf 1286173)) (node (lf 5973270537) (lf 1080990362460094566) (lf 5973270537) (lf 5973270537)) (node (lf 7181262891) (lf 7231979442191768993812) (lf 7181262891) (lf 7181262891)) (lf 819749699241558060))) (node (node (node (lf 1204363) (lf 702645111867277336) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 981884781439172662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295916691) (lf 138002668584982) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 8560226107782356140102) (lf 2056411) (lf 2056411))) (node (node (lf 7526974222789667537028) (lf 810733701544968220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550840499) (lf 116554944118848) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 7822230220957683957892) (lf 116559507701844) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819284142) (lf 981902373222563926) (lf 12819284142) (lf 12819284142)) (node (lf 7047258211) (lf 5682263784414951669772) (lf 7047258211) (lf 7047258211)) (lf 3482023)) (node (node (lf 2214846491) (lf 1080962874132135988) (lf 2214846491) (lf 2214846491)) (node (lf 50033081294923) (lf 1130507969201946632) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574827) (lf 882809985133166614) (lf 69826572574827) (lf 69826572574827)) (lf 100059853537291))) (node (node (node (lf 10000343173) (lf 6863008534118911098904) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 918836583665762362) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 137999715434528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 95667176423558) (lf 85768618377244) (lf 95667176423558) (lf 95667176423558)) (node (lf 1499191) (lf 126450683117632) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 1103500669249847366) (lf 15101305051) (lf 15101305051)) (lf 3309887)) (node (node (lf 5972893719) (lf 810742498040643628) (lf 5972893719) (lf 5972893719)) (node (lf 15235342531) (lf 1035947767908565082) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1071933684510277644) (lf 131407277777095) (lf 131407277777095)) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 963869283418030132) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 134699569905676) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 765696601867157530) (lf 1974385) (lf 1974385)) (lf 6711410695))) (node (node (node (lf 1630343) (lf 918817893578801176) (lf 1630343) (lf 1630343)) (node (lf 11611226276) (lf 954865382698156090) (lf 11611226276) (lf 11611226276)) (node (lf 1108004270019068102) (lf 138004682096672) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162391)) (node (node (lf 1543675923) (lf 1035913683316555804) (lf 1543675923) (lf 1543675923)) (node (lf 8120705079) (lf 981896877006602316) (lf 8120705079) (lf 8120705079)) (node (lf 69825364451415) (lf 1130531064315183192) (lf 69825364451415) (lf 69825364451415)) (lf 3473749)) (node (node (lf 50031738724379) (lf 918828890037256236) (lf 50031738724379) (lf 50031738724379)) (node (lf 6912860231) (lf 1035951067651424352) (lf 6912860231) (lf 6912860231)) (node (lf 62129454243941) (lf 8781587004781436207116) (lf 62129454243941) (lf 62129454243941)) (lf 83571944390680)) (node (node (lf 55528894275619) (lf 98964100431924) (lf 55528894275619) (lf 55528894275619)) (node (lf 6376005711) (lf 1103512759985618956) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 936857579513495584) (lf 2023669) (lf 2023669)) (lf 116555346771979)))) (node (node (node (node (lf 548883) (lf 126450951569419) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 8855355989767643299894) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 131956429430988) (lf 1130525562193559572) (lf 131956429430988) (lf 131956429430988)) (node (lf 8121147495) (lf 8781541999571487998020) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 1035911484024848408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1080966172667363386) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 1130514568553513002) (lf 6510288921) (lf 6510288921)) (lf 3211559)) (node (node (lf 117110136283283) (lf 102265856540730) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 1008922872817385556) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212113) (lf 936823494652723208) (lf 123710025212113) (lf 123710025212113)) (lf 3391845)) (node (node (lf 18143888187405) (lf 819754095341912116) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436383241) (lf 8456700010) (lf 5436383241) (lf 5436383241)) (node (lf 876645) (lf 7969930269934786052116) (lf 876645) (lf 876645)) (lf 94567328940076))) (node (node (node (lf 1597587) (lf 1008898685709058072) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1008906380142968886) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698569923) (lf 138004682096662) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 8781623065464292442182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647185) (lf 819740898383806492) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 116556688949312) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 1130512371275055172) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178809)) (node (node (lf 84023517546404981246148614) (lf 117659019280470) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592289) (lf 1035945568885309526) (lf 4362592289) (lf 4362592289)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (lf 3506547)) (node (node (lf 2080595991) (lf 8855355988668131672116) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 1130517864806744072) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1044939574134423574) (lf 69826438324327) (lf 69826438324327)) (lf 1035927978913873974))) (node (node (node (lf 11074117765) (lf 819738703521300504) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 102261292793914) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641372183) (lf 134702925594656) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 139277) (lf 918820093944234012) (lf 139277) (lf 139277)) (node (lf 34638307581975) (lf 8456536128) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1130534361642156102) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 2214797321) (lf 819749697295401004) (lf 2214797321) (lf 2214797321)) (node (lf 1613893) (lf 1035947768177016922) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 7305604284502109274124) (lf 131407143526567) (lf 131407143526567)) (lf 9060515851)) (node (node (lf 2885984291) (lf 8855419039062914973748) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301387) (lf 1130494775330652172) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211025) (lf 8781541976481743814682) (lf 7584211025) (lf 7584211025)) (lf 7114063879))) (node (node (node (lf 92919001325701) (lf 8265096191712208519192) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 8486484160886587736122) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 1130512369127571492) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)) (node (node (lf 12013707411) (lf 85770363551772) (lf 12013707411) (lf 12013707411)) (node (lf 8120606745) (lf 112158239916108) (lf 8120606745) (lf 8120606745)) (node (lf 105785658228184424664121374) (lf 1130534363252768862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408215)) (node (node (lf 85232590831888008332066826) (lf 963864885371519020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117661100425350) (lf 123153759010912) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584161895) (lf 81366008119316) (lf 7584161895) (lf 7584161895)) (lf 954848891969896476)) (node (node (lf 95119098552483) (lf 837769590544482358) (lf 95119098552483) (lf 95119098552483)) (node (lf 7449731147) (lf 1130488178797658132) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 972891874627551264) (lf 2007219) (lf 2007219)) (lf 1035945568885194763)))) (node (node (node (node (lf 1138821) (lf 131948912394251) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 954863183272247350) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839167571) (lf 16441933846) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 8781587035567761784900) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 837761900137103388) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862459154448) (lf 102263038083130) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 119311441764505) (lf 1130531061228175402) (lf 119311441764505) (lf 119311441764505)) (lf 3326247)) (node (node (lf 99516071190661) (lf 11275108416) (lf 99516071190661) (lf 99516071190661)) (node (lf 96111964126363120197550110) (lf 1080980466318475348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958095056) (lf 7231979435594699227144) (lf 123709958095056) (lf 123709958095056)) (lf 3408231)) (node (node (lf 1279039888305586188) (lf 918833285130879028) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7047159889) (lf 1103463281693196296) (lf 7047159889) (lf 7047159889)) (node (lf 925773) (lf 8560262109091584475156) (lf 925773) (lf 925773)) (lf 98965106720820))) (node (node (node (lf 872488965) (lf 774702705502683160) (lf 872488965) (lf 872488965)) (node (lf 127554691580068) (lf 100063612010550) (lf 127554691580068) (lf 127554691580068)) (node (lf 1531272257522515988) (lf 1130507970409906202) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 8781623070961850581072) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 819740902544556060) (lf 647199) (lf 647199)) (node (lf 3557187621) (lf 117654858416192) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066907) (lf 1103500669115629636) (lf 122610245066907) (lf 122610245066907)) (lf 3359035)) (node (node (lf 18143619768341) (lf 123156577419360) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 1035945569153761366) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7453151215494289850380) (lf 61029942616103) (lf 61029942616103)) (lf 3424633)) (node (node (lf 6375596055) (lf 954862083760619572) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 1130531058946473992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 936857579513495574) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 102258876825607))) (node (node (node (lf 7231862348606289805445) (lf 954846689523925016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 102262634971194) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 138001997414432) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 270353) (lf 981870487788011548) (lf 270353) (lf 270353)) (node (lf 1107989974220161190) (lf 131948912394304) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1130531063375659082) (lf 14832803997) (lf 14832803997)) (lf 3408201)) (node (node (lf 119307280490633) (lf 837764095804915756) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289283) (lf 119854821359706) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 765688905285763084) (lf 135805189808295) (lf 135805189808295)) (lf 92369178386456)) (node (node (lf 12013838499) (lf 1035926877187637300) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 1130512367516958732) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175186152) (lf 936853181466918944) (lf 16175186152) (lf 16175186152)) (lf 8053587975))) (node (node (node (lf 756683911430455428) (lf 954846691940007960) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 909359) (lf 1008908577824047162) (lf 909359) (lf 909359)) (node (lf 6510288983) (lf 1130507971215212582) (lf 6510288983) (lf 6510288983)) (lf 3277083)) (node (node (lf 945853788618653843) (lf 94569275097132) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1531963) (lf 1080976068272013388) (lf 1531963) (lf 1531963)) (node (lf 123160269373654) (lf 666607513118081032) (lf 123160269373654) (lf 123160269373654)) (lf 3391835)) (node (node (lf 120407060603027) (lf 1008900881645305900) (lf 120407060603027) (lf 120407060603027)) (node (lf 5436399685) (lf 131948912394340) (lf 5436399685) (lf 5436399685)) (node (lf 8121032805) (lf 6272586620770541846548) (lf 8121032805) (lf 8121032805)) (lf 100066833522742)) (node (node (lf 95119098552453) (lf 837769593363054646) (lf 95119098552453) (lf 95119098552453)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7305766428382346068006) (lf 2023603) (lf 2023603)) (lf 123154362826848)))) (node (node (node (node (lf 1138823) (lf 9060728952) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 963870382527004726) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 138000118136854) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7674755370644922777670) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 6862963500321660567580) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1080976068271767616) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638552) (lf 1130512370872401982) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260715)) (node (node (lf 117110136348821) (lf 112161461190732) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911309487) (lf 1080980466318524500) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 7969885227341442498568) (lf 7181492323) (lf 7181492323)) (lf 3342701)) (node (node (lf 120956816408724) (lf 1008905279020466228) (lf 120956816408724) (lf 120956816408724)) (node (lf 12101532535098593296452) (lf 134699301470216) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 630829) (lf 118753161642006) (lf 630829) (lf 630829)) (lf 98965107064884))) (node (node (node (lf 1409392645) (lf 810731502521712664) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1080963973644107830) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 1130517866014703642) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 1187975) (lf 837755299309240348) (lf 1187975) (lf 1187975)) (node (lf 134152566751396) (lf 119855223881792) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029675162) (lf 1130531062973005892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522875)) (node (node (lf 2214797335) (lf 11275321444) (lf 2214797335) (lf 2214797335)) (node (lf 14161584323) (lf 117656200757334) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8559955859918876213260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 53330676293661) (lf 954862085505450036) (lf 53330676293661) (lf 53330676293661)) (node (lf 119860459298954) (lf 134699569823756) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957436235950) (lf 1071971067906097174) (lf 131957436235950) (lf 131957436235950)) (lf 102261695397895))) (node (node (node (lf 319495) (lf 83569997774872) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 8855355991966666555450) (lf 3020201997) (lf 3020201997)) (node (lf 135804653068487) (lf 138003205521440) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 14026940557) (lf 85769021325340) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 8456699968) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690034775) (lf 1130525566220091472) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 118757524668552) (lf 7822338316140471222316) (lf 118757524668552) (lf 118757524668552)) (node (lf 116561454579844) (lf 1035951066443448416) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 7674737324360576057356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 819738704125280280)) (node (node (lf 12013887651) (lf 98964503035956) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 1103503963892465676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 936856480001851424) (lf 974899) (lf 974899)) (lf 112158239719435))) (node (node (node (lf 221195) (lf 963853891194765336) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 102261695742010) (lf 4228243495) (lf 4228243495)) (node (lf 5973401625) (lf 1130517866820010022) (lf 5973401625) (lf 5973401625)) (lf 3522845)) (node (node (lf 46732801155093) (lf 98967321657396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414162721943142426) (lf 112158642733132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 855758700152012808) (lf 1843297) (lf 1843297)) (lf 3539291)) (node (node (lf 981870491076804746) (lf 94566053871660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5973352519) (lf 131949851967588) (lf 5973352519) (lf 5973352519)) (node (lf 15638249640) (lf 936830091722489876) (lf 15638249640) (lf 15638249640)) (lf 117659019567190)) (node (node (lf 774711505958748292) (lf 1008906378532094006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7583965261) (lf 1130507970007253012) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 7305793463174249873470) (lf 1859795) (lf 1859795)) (lf 9060565092))))))
set_option maxRecDepth 524288 in
private def p25803 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc444fb410382063af473685fd0be218a416c8a5313ee0c443324f958656294a7c9c4070bb11a8e123869d0d361cc43a086910d463b6479e83110a663e3e14d85c70b793e2630b84e50c69040e75e8f89020617f42f882d9140619961988c5082073e247c981031d7a0b34610464999420fbc65642bf810e18a47c741039d7a308402e808704ae18a463b82bf18da08b40e98ba704a63e1c0a18c8901a6096c0358bd50c9206643a08bff0cca039c08182e105c62b6215fcec10bfa17a40f282bf1d7a03b45ff82bb134a0b9c4f34f939f123af461b4f899f123e4618a830d15b53e3e129802d1d813e360e582529f1715a456c4f8986163e2418785fd0be20b645014f898bfa17c416c8a428207021c313862903322ffc08181870301066604386270c5206627c3c0870c4e18a401b803917aa2ffc0ccc0ed0332060a7c2c2a3062a0bea7c1c13d02722fca7c0c6bf0d961bfc25647458e8e1d147584f7f986a162461e4e699cd22e727bec5f90be217142e0857b0abd3dee138827318e93de60238ecc9eef0fc41f68f6497df03747a24bc59eee2fbc5de818917892fbe0c7818b17dd3dde5f98c31031a2f225facbf5026e306a77fc0bb1dfe1a6a5e5c73f0d31097e12f8bcb17a13a1e0248e869eeb189c6478e8319193c360e88f0c9ee7189c1df8f5b078a00dc0484f7180be3b64107853b19193dbe398869098d704e4095425f84be096c6354f6d8e62192a7aac05f1ea93dae2c48c7c9ed304f40e14f678c4e0fbc1f98f6598fa3a0c63d4f6380ba02ec78f81329ec3189c225844f09fa32127afc0db01751ade3a386b69ebb0cf41f04f5b8c4e022c74183bf17ae0f446624f5981ae034c5d04f578d363cae7958296979709645e54f55807201aa7a9cc7d0a76330a796cf2d0125194e3a086529ea33b5414b4f4f81be013c052468f8102017c0e88f3d04861a3c3a0869a9e3b3c743484f4d80be3cf27a5c5a716a53d260d3818b017602447a3c6590e7e19427a2c085008a0292543c629151a169c54341a38c56011402381a29e870fbc1f98cc28c7b18f47a0c65d01753cfe39886ce9e7b07441064f3b86720daa771c0850c4e3b8a79cc13500e93cde19c844f06d53c3e31485fd0be23c3a79ac1431da53cce7418cca9e6303ac78d463780ba034c0a180bb0cb2197431b863d0c8e19ac797c06b000604aa735c0491cd51aa635480ba9e5b194c795c7410d453ca604580c69e4f3c7c05d4f1b9e3602ea792c7310cd53c8e06b83311dad3c861988c569e3f19ac78ec7310cb93c6e32f8e7902551aa633082998532190e32186a89e3306bc0d98c2c9e2f01fc0408c348d5f017415d813b05e604ac3578f158e7e199a769c06b01763b4c32346778e4619da789c62903b20952788ce7f05293c3e16d83289e1b09cc02f86290176197431e83230d220b1c1054eef8bfa17c416d8eee9e1706bc0954f0980c601d2783c22d00ed3c1619882948d1b1cfc346407380c601ca781c7410ce53c063138e8307aa0f446678cc106ee338277fc7410cb53bf631b868103893bee3148eca9df3017c198820b03861a3439f86809def070c77ac0bb1de73b4c3404edd8c5217f42f88edc9de318a4313808703013bbe31483229ddb18dc323806a9dd719b439186929dd304ac0358ee78cce1cfc3234ebd8c523af2772c3c507613af6192828b1d7a0c8a771c3d1077d3b8604583c29dbf190c34a4edd864a0a2c16d4edb8d2a02ec32186609db307441054ed7852a3b5605d86a11da71cfc32c4ed18c4e0fc41f68ecf999e3a0c66c4ecd80c601e2765c0c106493b2630686331c9339243124ec78bf217c410d855a9d8b012c7324ec381ba01da760c6290c4e3afe04381849d7b17f42f882da9d7718a414783249d73076c0ee86048c8b191439e4eb78c0e18b275ac2a505b53ace30785710c4906460b381909d63183431a46ab8e861aaa757c1131d5718247554ead8c360da42284eab854a0b02754cea50a153a9e37284368c33186431a4ea58dc61d0c3834ea38c0e108424b84d7022a110a750c607054e046c1604e9f883210da396c72d0bc91b9639c86e49d3b1bf438686bc9d371b8437ac7470de93a6637a87470e653a5e22886e10ddb1d1c37646ad8e721ab204cc09903413a56143824c9d270a141274e918a123a3e39b87390e113a362388e8b882e10d2744c307061202240ea8287049d3a1e031823300f13a161a183ba9d07022c1a183c295e3182415f45679d062bc42b3857315e52bc657d856915e13a0e5778aed0ada2ba2740c2971cff1a3473ec73f0d410c2631483088d831cfc3604e7b80ce0dc430e836e9cf31c8c3364e77854e0afa73ac06706e139ce033836e9ce313441ee440587c61012737c4d107c139b63148a929cd7018c119807688d3041c0f980328777022c1dd446388d217d4231450f8a1e18b2734cbad09522eca72ec08b067a3972733c06706760dc2732c0631cc7038403b4e6180c60dc272fc06301c201d272ec3cd0775396e2fd85ed1cb313643164e578512094272ac1d90499394e39a870f8e861c3a728c5fb0bda393e268862c9c9b086c16d4e4b8aaa3902724c7331c8f1d1c3a24e4581ea05fa721c425084e00ca720c1d9050a08aa71fc4df083e12aa71dc47707fa38ea71ec47d091a2ac250ec47d091a287271dc369073d) (q (ReplayFast.packedGroup 6 0x5a42548ca10bba152478741698952007c31381690b82174c3258ff50ef21e2604583c3004a407a3bcc64b0c5240b43c480c700ca019c7be87788f1318a43c44ff589523dd4795c389192d192e314808904aa008c80e4169861618ac3138169047a09ec818808b1d060efc1e185c10062009400e833d0b8e031c1f080c901363cac0ff8ff518de308c62b813d0c9540c60b4827b095206cc03f805b200e334406a83e70176197439886910b8a14cc1c18cc31f9631f416781d1042140be045802507851e260428bd904d2096c3c4502d991e18a406f8c5920572f64134902384b63fba80fc6270116409c1df501d8c5202241288255018e07548114ff5836601fc02d83f107063fac62d4169895206cc03f816920423d267a48f7482d318a464780891f4a09540e5901e803f05a47fa801f018a0a3c80e8ca6803f18a400f8325194d40a62e3829a803f18a417c901d192a008c00f82549feb059c0b4807f00b63fd481483f7205609bc14782891fe232247f080cb006e096c7a3808ea05740a431385c12056022c1df83c308160094063502ba05217042e98ff50952328466b8f0f1f960e2466150299fea40941c18ebd1945409675e9000a02f0e0c6484ff58952189c31482f9202e008c00f8025018a09547fa501d80fe18a417c8c9501123e941448251204209546428cd50396075413f901d204a337a80ec05b01aa0f8c80e50278816031a80bc4a902d201fc31482f9202e3ffc0448fa50512094412a81cb03aa408480f9025818e408e06f826ca04318a4044828904aa00c431383c2a03f016c6688c7d01aa0f9c13f901d8b8a406e2998edaa02f0be47a4c3f106c612a403f805b0c4e405c1fb9019191e3134807808b077e034401b83c504ea3d2280cc5f90be202247d282890b8217142e9855ea02f12a431586270c52405404583bf078600c419e83e1011a0e0c807828904a940561c18cd0a02733bc2278c2ea0232fa47718ce09fe3329c6518bd509523fc2807cc9517a232442548ee3191d40366178cad01d60be40b9500b984230942d683b68cc7198c05d500985f20ece2c485ad0765401e61684a91849401661783ef1849400e7ba83ef19313ff67e38ffc9d9f189c76750018c4e327c6538e83095232827ffcf75095232527fecc8904fa32b27fdc3c5077d3fe609c812c9fef016c09e812c9eff06047bf8c44876f16241db4fc784f63f1a7fac3c3191d0ece122859f076516b613d82f9001e00440b983af048d16a62d485ad15b53eae09e8faa9e873d0c66783eb19b1192e02d803b00d6192c39886a5052e3f0c12c8c889fe7196405d4ff19dc632827f7c32f05f2254a7f6c27104ea32227f5c0bb1ea2196439f86a11f86322412c8c6c9fd302ec32c873f0d423f9e198829a9fcb3c5c61a8fe383a23b6a7f0c62707da0fc46508e83193d3f7e7ef8281050631da7efcc8704fe32b2799cf3319a93f761978abe9fb716245384edb9db608327ecc1431dd13efe31383ef07e63efa7ebc58919111cae3a1872b0bc93f560ea826c9453189c3148a29061a0c4453a4fd38c4e18a44fe8abf062a292a7e8c2f9062d3db67b686a49f9f04f406882731dd13f3629985c49f9715542e24fc9806e00e45e7819917f13dde3138f769f8f0a0c64c4fc59f62171c2eb8555191a315c64f827b01a63f0e197829a9f830b2c6504ee980b63cbc3818695041600340028ee89e5f016c327866f1e5d3b461fa8ed09e3b3c741074a298c4e18a4514830f13e53efe62c8e8318ad3ef639186c49de702ec77981c89f770fb405d4fb99e4a19d27dbc66514a53ed662282f919311b5636486d49e8f3d1c05d4fb38cb602ea7d8c0891f493e6e0a88f9a9f5f3db432a4fad810209027cfcf9f01753e963148fa48d731d0c35c4fab80b603440d481c302563e0e792868482933b040768f8317da052460c4fa98bfa17c416b4fa78a9a0dca7d2c1d9050a0952439c87301f603fc469487390e604044134fa38e0619020c1c019008a06940c14ef59dea071a7cfc7230cbd05467cf8c1902a22e6a7cfc14502822e827cdcc2b18be04f45d84f958c5617a42fd8f948c8b19143744f919d1e142a789c4ad0e921bde3a186f69dbb3c9434e4e7d9dba0b6239bc7390e6d1b8e33080ba8d1f1d0c37141819d7a040c48c81030bfa17c416c890d05ce2502081c1031d7a39f47898c2118a206a402e8f9b0c56189c3148185030200b4010802f01da06947cf8c890d1e3cac6568f9107de3e861e18ca09f2309c40408f229e57031c2e085c501be15ec2ee468f991209c404080d71f36189c1e18ca11f220a3463b868f03a214cc12185bd0d36171c7954f91991209c40408f9119593e7e61081a900ba189c31482bf04aa028c1378289077e32b465080831f230fbc7914f139e263e742fe85f105b13c4e2fe85f105b2199631486649cfb3af43148c371e2639f4332cf910cca39b273ecebd186e3c4c7ce46998d3239f414a4f9d8c523e72789cf131d7a17f42f8821705ad3e5624a84429f1718a47d04f139d7a040c7ca8c371f3618a47898f9f04363e2c7d0c957130e0c3c4ae4f8b986e099c1178c4306562b247c58ad09f3f30dc314832b1f3b3e445294f9b8112021413487909f2b3af461b86291f2a3af461b85fd0be23e6616b8f909f2f086c16b4f919f22290c1878a028ccb) (ReplayFast.packedGroup 6 0x27dc0b38faa94f732640448fa5190e0c2c7ef81b100fe189c6178a6b89fa03ac167844b1ec5225e1c3838319d2338428884f8863b06c403f805b112e3ec41468fcb191a23c418e86cf0e62197413a80ba912f189c27e81b104ea225c47884570c7a31d46498c1f028a0b3c77448f191d2330c64683e320323312474c36307d60f94647901919a1225e0d8807f00b602ec32e87310d9e1a4418e869d191a172c1448fcc8d3b189c27e844b036201fc31e8c75012a307a31ec2890b8217142a3864b0bb9172e02d862918f63234044828904aa072c106431d8c4e13f422584f900b609f419c836b0a660e1c1c185c505120c6e6488511192509f61b18c8f2032405204ac0eb059e3d8a00fc095003e0976313825c803f034c04a8cd5003e3af46534261850e0c9200fc01f012a33bc1f7807f00b606c414180bb0cb61d04339869b0db609847d890091929098600f809519de0fbc03f81b100b60a0c05d865b0e821a6c6428261192a162417c81d1048d098604a801f19de0fbc03f81b100b6172c0b5c089050618a47a8825704a607541308c70812b007c0b58095063609f406580d51d7a3fc213ec095003e05ac18d83c104fa022c76881b300fe016c31380bb0cb21cfc3288ebd20020e0c2748ff0863706cc03f82f901a609ec768805b017618f432f862f0e461b1418e831b0c520b9c54b463d9da209ec02d80bb0cb21cfc32886271d06333c1c1808b0c4e4044274c25b1ff618f2104c53b06fa31e204ac09502d6022c313820909d20a1c1e19001067a0df464e44e9841205ac313808b0c521a721e0cebd195908260b5808b0c4e0f0c19e9024812b05ac045862707860cf404a8fb11fea3ffa04ac16b0116189c10483c3006209bc31483c104a6034c12b801f0be2189c0b58e830bf2158c04583c3067a0efc76881b30c5217ec3c4862f09d20fdc771809515262a342d28a95080e29ec26f846b14d5025603f805b0176196439f86510116189c1df83c502ce02547b98bcf0a761a8a274c62b0c520f842ec80a309d2059c5498a8d0b4a2a523c4cccf06fa33021e0c01f1ffe32641c183c10196403a104c16b0c4e034c1048fb11ffe1e2472e8ff48f133ec480b4209803e0c2c7ef862702d6022c76881b300fe016c31480bb0cb21cfc328820907821a7612a8031078518f601b809289d323c447785a511d10f06317801f1da201fc0d9830b1fbe016c05d86610e061c942f8862702d63a0c2fc85631ffe31d429d8b850b1a16e2104c08b00fe189c3148c9904a2095412b803103aa0f0463983c51e0200ec0498be882d712a400f8ed1036601fc274816b191e0824650828b01a618f2104c4a902d6323c274826f003e336476881b300fe016c17c862f01a602ec32f87230d8a1a720b5c4e904de030c00f84a919b23b440d9807f00b60a1c7d28ca118fa18bc06980bb0cbe1c8c362816b05920c720b5c01f1da201fc0d984e904de016c25480d30176196c3a0863901863e9463e8cd9050e328431780c502d61a8c2998f531cce32c401e837306e2112c199801304123d8c80346a38176198438187250b9616e2274c01f095233642748c8f04fa3b440d9807f00b61a8c06980ba8d47007c25484e9191e1a8c75e8ca08d47197c39186c519b209f40d982f90c5e1a76195831a89d3007c2548cd91da206cc03f80d309d118f67868c7c89d3016c31480891f4a095463e80230062072c1408edb0a660dc47a94169859231f200fc62702d2007c12ec08b1d060f0c665833d06fa32f20b2c08b0c4e0f0c012901f0b81007e0b4801f00fe016c66a816504ba09bc146828f051232146538c9501a607440d884e9199618f41d686a31cd918f602d8edb0a6616f473385d3197a0e5467644e987d63b6c29985390b7a174c676425d82ca05a466a801f00fe17042e9864b19da325478c827101a61714299805b0712332c7e58c8503a23cf476d8691075a1cc434e824682cb05a466a807f00b6337c06a83e302ca09bc146828f051232146538c9503a206c476d85330b7a171c12e8f5082cb05a466a8cdf07c6059464a8f190b8a14cc0b48cd507c6035403f805b0706332c7e58c8504f23f8a0b2c5c10b8e17140b48cdf01aa007c03f805b0c5202247d2825104aa321412b802303aa031c2ee826d04e63d442bd809702ca225a0b4c07f0c4e06cc2548169018609bc146828f05121e242748c89200232841df83cd01a60e2431e8cab0a66174c2de44e98f1205a4144828d04de030c25481b3003e01fc3138cd71d060efc1e6902501a613a42e98cbf195e0e546664cbf87120df465f44e980b616f4299863d09d231ea31ec05b07e218f402d869106fa3cf463c502589523dd47fac37d1915335e144828d04de016c6478c7d01a613a42dd85d319ae0e246618e67072a32c27a4c25d048113a60e886290b7a14cc1068edb0d2213a43988a950d3a1b0c120829306351e260b4828f0f1240041c18ca28f1305a4146826f018612a40d9801f00fe189c3c48f491d060f0c19e8ff5070640761c78cae9feb40746624f4980b6334463e80d507ce074405d8edb0cb2196c299873f0e8216f4350869b0b8e0a5c2c982468f1305a414484a91e9105a6254862902d23fd42e08789064a32823c4c6270f113fd60b486271fea022c1e1833d204a40b61c1901d86fa32d27fac5c50b82))) (q (q (ReplayFast.packedGroup 6 0x172c2a3839b192d39b62b18cd699db3d2c5a74ce9994216245aa4ce78b4e29ca66bc5cf19a7189c5ad8b550b5e2d42668c6270c520be43178a74999b112c02d8c8d08ae307c64980eb028a04b2665c6270c52332c64a8cef1d060be47ed8cd484bb007c03f8cef192a097465f8cd499933e0c0e44cbf86720eda65ecf1d017532d613c8ed88fe7189c0448fd70fe532be31384f91e86331472e8511195e0e4c6644c798c5e07b41b48b528d3f1d0436d43bf81160efa278c62707ce0f8c79941ed8c5e13c20a8c1b1003e01fc007833902e60be413e401f81a63af400f8fb118f207b43138c9f1d060a4c7f686491979007e777801f0b4631e40f68627193e32fc7418648803f07b41e08ebb003e07b431384fd09f232d463c84ff089601fc0348c77193e29746288e830c7a3dec0a881a7194230846448cbd075a03ac0e88ff70cce19b439f87230d021a7c0e28167048d32d60f68cb5199a0f041f48ebd04ee32f2666c3f70d4532d60f68cb507820fa475e8cbf9fbe32f663c801f0c4e13f422581ed00fe016c64f84571842329407581af028a32e605d8f1f025932d675d8c79003e189c27e81ed193e115c1cc8ca498f3007c31384f903da0e0c75e838714b92a262fc85f104de17042e2855f0ba609cc63f4a5d9946144465243a78c4e13e41d383330672225c36fc6271dc10e9e1f9862709fa112c27c805b06d60e1c29d8c788413171c3148a930b5618a45438a8883db034c0f682f904120e9c36f489f87ee0fa476786a3851a1a8a36fc08b0c4e0f0c19e8e83195e08f40b1862b0c520e3c7ad808d04b609a462b81a10316227a1d3c3a7003e08241f282448d471a8c2e042458116189c1e1833d048a13e2202c511070e0df465c43a78c4e007c10484f901160f0c19e83bf078a3a0c0f6827b036201fc02d80bb0cb21cfc32883a7195e00f41c78f5b04b6024a1d3c383048b0e1c1be8cb90a2232d2104c1b1003e016c313820909fa13e422584ff076609146618457184a334c0758145025a199c39f868118b20cbc0e44293851a3f2a122c01f03da08241d9862709f213fc27e82f904f606c403f80690c520fbc1f183a7075a297465e84051e861b7c67084570cce19b4203873f0e46319c7cd8a8f0d021a7c0e48293048910161468404997b0c2c2fe85f10c520b7c7db4cad8c52315c531c32f14a510162e085c5080e33142a385dc8767189c27c83eb112d08260f6827b0362007c03f805b0c4e02ec32d865d0e821cc4339869b0db619ac10484050766330c61284fd01d6112c22b812d028a334a202c20903da09ec03f81b100b602ec32e87310cd6196439f86a10616007c31384fd08961b7c5318665080a02546124a63851a17042e285491f891b7e31384fd0896016c6678c2f08ae03ac096814519d11016313801f09f213fc27e844b03da09ec03f81b100b602ec32e87310d2219ac32d87410d36196439f86df05f218a433281d1048e0eac04a8c2f190616f42e38405184e101c5318a4706223b62641c05b203502560d8807f012908260f6827b00fe06c402d80bb0cb61d0436d869b0ce6007c3138209076629ee27c8897870e0e0c669851119a11a2e7a98fe287670be413d81b100fe0eca104c1ed05f208243458cd9051a17043bc86a38b8a15242ee468b803e189c345828d112d08260f6827b00fe06c402d80bb0cba1cc4348820918fa0b2476c420983da09ec03f81b100b602ec32e87310d9e196c3a0869b0ce6196439f86a1047a0c2c00f86270b5a0e0c10484fd09f20a44225836b07120e1c29985bd0b8e1a8c28885d319cd1a8e7e18c5a8d1707b413d807f0362016c05d865d0e621b3c32d87410d3619cc00f85ad0706082602d862709fa13e4225836b070e14cc2e28ce10a2233a20f6c1b1003e01fc313862903da0e940458e83077e0f0c1e28031067a082418d902104a6095c3518ecf195e0fa401e8f5b1e5a1a2a351c6271d060fcc3c442098c4e13f4225808b07860cf41998e830616016c18d8fa520423f7c05d865d0e621b3c3c4820918de31ea104c05b04120daa18dc3a506363dd20f6c1b1003e0c7453d81ed07e60fbc80180891f4a40147b382cf1f9e31620f6ca7b050606c400f807f00b6189c05d865d0e6219ac0f68fb10d46323460f84fd01d6112c22b812d028a324a351cfb10637189c27c838707060c6a0f6ca7b003e29ac656801f03620a0c03f805b01761974398866b03da199602d862718f6307427e80eb0896115c0968145190507b6044828300b602ec32c873f0d420c2c2fe85f10c5207b40628c6f05be32f41298257052a0a5c33285a50b4e1a8a65ec65d0e621a4402d803103960834658c53306e131be044865d0e621a4432c873f0d420a0c02d86290d16095c12981cb04160b3c611468b85060a541978c5683db022431586270c52094412a8257039607540f684fd09f2192c22b851a83db196439f86a10d160a0c637803b03da165414b4cad850601fc0d8805b01761974398869106c632b463e8f53041e0b3c6124cad80fe189c5c284f9070e0e0c63ccc830a2231fa5c2c33900b602ec32e87310d9e189c5c24c7183963b6a535c28300fe06c43138c7514d6307a5c2c53b152b0dac546c44b09f929ee00f831d061617f42f88629193233640448fa5190e29ec1d682df185e199407582cf18ce) (ReplayFast.packedGroup 6 0x5447d88fed0176196c3a0869b0ce60a340f6827d0b8a0a4c2a48c9f071232aa13ec28d00ca007c03f86270c520be43de8173001a090412d86a30b8a031c2a480df17ca0a4c1c48bd683db0a347d885c5052615247958c8c82a33c0400f807f00b6189c0a88fdf0176196432d865d0e7e1d0439886a10ce61a6c36d869104fa07b41d38c9f18ee0f047418ca11e7a0edc29983370787399c64e43a7803e0dbc7ef8f0100fe189c31482f914e205cc006824104b63d6c1d38f6b190d0e9e780807f003e0be4314862714ea016c79e8a6f201907b613e836f1e0201fc02d81511fbe02ec32f87230e02196c3a086db003e189c0f68ca3193e31dc64480671d06192c65080c1074e399c64e833707620e4c1e28373194a1044225845709fe13b465343a7811202ec32d87410db618a42998edb0396004412983b104ae0f147a885c7082507b613e836f1e0201fc02d81511fbe02ec33087030e4a197c39187010cba1cc4335801f074e321c63d8c750cca31fc0338c850c9607b431784ef0182112c27f83c2874f09f4780807f00b605447ef80bb0cb21cfc350801f0c4e18a43c48089074e13c4062853314d631bc5378b590b4a3d4412b83710062094a537c6270c5216bc2d58cc114e129ae6678f1d06e51e2613e8151003e189c64c8a6b199618bc7ee8c4c89e3022405d86590e7e1a843148cbd1db60b1c0e58a2904a6095c14a43a7811218a4278427d86de3c0403f805b02a23f7c05d865d0e621a4432d87410d3619cc00f836304fa0e9c3c482f918ee0f0429d8f3c8f1317c42fc8563003e01fc313862914e229d43de817302e229bc00680e9030e16bc1208c130f12095c12d805317d2227e06f80a4874f17c40a885f906c6158c7ef8f01003e01fc02d86270c520e9c63b8c890782022429d8b4f1db62d4c0e585a70b97094c12b8f50874f007c1b781510be217e41b185631e0201fc02d8fdf0176197c39187010cba1cc436786270b96321c1d38c791909172e00f836f02a209f42f885f906c6158c780807f00b63f7c05d865d0e621a4432c873f0d4218a42e580890c96030444f85c71ea20a6c12b8a2904a60b1c0e5820a913f17c42fc83630ac6007c313889f0a7633b4669489f803e0dbc13e836300fe016c05d865b0e821b6c31387891cba336419c889e8b970d8c313862919323dc429d8a6f062a2d4a278c25509e2094213ec5f10bf20d8c2b1862718fe1764670853b19da2d420a8cf0100fe054413e82710b9629cc64f8c7703a2320c2de8e670ba632741ca8caa94e701fc02d80bb0cb61d0434d8673003e189c31482f914ea1ef40b98171001a061c120825704b60964544805b0176197439886910cb21cfc3508ed919060c447c745cb86de3c0403f805b04fa09c405d865d0e621a4432c873f0d42007c63f8ca303a23b6464182c70b7a28a4814427d9e02054413e8c9f0b5b18f4644427d8b5a3c040a8801f00fe016c2fe85f104ea02ec32c865d0e7e1cc435086910b963dd463a827d0b8e0a6c16b8a2884fb01fc02d80bb0cb61d0436d801f0b8216f40608c8308260044772415182a209f4138801f00fe016c31386290176196c3a086730d3629cc63b82f90f7a05cc0b8800d030e090412b825b04b22a265e78f4f18d129ce32e87310d22196439f86a100b63b6479e82c70a6614e42de85c70ba60a6c5148caa84fb0dbc00f86270bfa17c43148ca305f20b5c5148a4a82a30d8c1b7801f00fe016c31385ad20322a2464481b10176196c1c4837d0e82325c64586730db6174c72e81510b8209f4060889f87620f1420945ad86de18a463f8c91194609fc044828904aa09440d884f18396095c78c43c3882a171c2dc853306e50dbe00f86270bfa17c4314836f07ca0fa41f184f11d9e227c75d83c31d06328463e85ad06390f0e1f283e30c4e330c04583c3067a40722d6c2df184a0be416789f286df3af41fb8eef0bb20e0c00f807f00b6189c314836f1f623ff467481b101761974398866b0b5a173c7868a7319960be466684fc8b5b3bbc1b78fb11ffa01fc02d801f07060fdc2ec8ce9036202ec32d87410db61a6c33981630c4e18a42d6436f9e023bbc7ef83f70bb20e0c00f807f00b618a41b783c118ee33a42e78cd7011214cc7a88edb04ae3e321b7ceef1fbe01fc02d80bb0cb21cfc35083f70bb2007c313862906de173c5ad8a7319830c3c14d436f9dde3f7c00f838307ee17647368067190e0e3c660833b06de3c762258095185d33a631383c1193e32242e78e8319d13c6603f805b017619743988691003e3b5c10582c7145116b67678c991f6a16b453983ff07613c3631385cf0c5e2d6a736c5f90be239b46674eef9d760fdc3518eef1e0306c40d78c209ddf0e0c00f807f00b6189c7778c9f18ee3a0c31e82731942322405d81d10cb6320c3a085c50b7a19cc36d80c30182171c7a8825704b609645ea8c6d009e02a405283c5030e0ed411f81709ddf007c03f805b04ea02ec32d87410ce61a6c77782f902e600347a44eef87ee3bbc2ee807f00b60e0c13a80bb0cba1cc434885cb191a019c2a3838f06e20cec64545cb851218f42e285330b953bbe03f805b070609d405d865b0e821b6c339801f0c4e18a42de8eef05f205cc539800f001a0ffc64183b11ec93bbe1c185bd0a661704144807f00b602ec32e87310d22)) (q (ReplayFast.packedGroup 6 0x33540408139089e32e20a8c4ef01be3f7c31385f101a60d8c7a185fb02a213f427c84670a220e0c44b8ce118fe020c5c2415181be3f7c0a8808701a6189c314818501ca03b41b18f4300b60edc05d865d0e6219ac27880df1fbe05441db85fd0be20b7c06983631e86091415f825707690ede2fd85f106c611ac2fc8563010633646128cd51ea6113c3f743b586c617c42fc856300b60edc76b8f510a762a1c1868cbc848b054406983631e86016c2098245076a0204345415186c63d0c00f8c45187a30cc0a88639835630c20a8c53b0106034c02d82c91979037e00f86270c52054431c80650d460a341498c3b010e3bc40c280c701da037a31cc4ef02a218f40438ef101a6189c3148185004203b4366828901ca09d402d864b09fa112c31c8c75183a2fe463e8081027204b433687230cbe1b6c05d46398c4e054431e808701a618a40c2802101da00bc13a866506e218e2332c6270c9613f422581510c7a021c77880d30c52061401080ed0d9a0a24072827500b614cc3328f3d0102074434a8c830e0619bc36d8c250e030b3c09946db8bfa17c416f801f03020eb412e464b82a218f40438ef101a6189c3148185004203b4366828904ea016c3258c751f9230745fc8c85010204e47bb8ed28c97054431e80871de2034c3138629030a008407686cd051200bc13a86650c720dc432581d10102016c2998c831e7a0fb434a8c2d181e1c0c16781391e5d1b3613a85c50b82031c06f85dd0a8e31ec2778639984618e460240df8c56037a332cbfb0c72307a31ec01f187a007c61d863d09db30d42c3818082a318ac313862909da021c7788185004203b40a886a3051a031c06fc0df0349054627684ef01a6189c3148087030a03b42fe85f104ea0b7c0a882890826198663e864b984a301c31cc2cf02723ba2277c1b503563062209c33907d6020c13a86270c52021c0c280ed01ca016c05d86590cb6197439f87410e62191c31c866b0d22104c27784f1983a2fe47b08ff889df189c3148087030a03b4072805b03a2004c01c8bed059e3b62209c6270c52021c0c280ed17f6307c2098c7482a3189c3148087030a03b40178019004200b41b185f90be217142e08f7d018e0954299855f0192174c0a884fd09f23e541af902c82a309d41b185f10bf6054423584ef18fa309466a844f059e2422277c05b01060fac1c18c911fc631fa276c01f187a13b414685c50a920e2462144ed803e189c27784f9070e310428884ec89df007c61984f1051230d40e883eb010609d4069805b02a20e2476d8c430a6613bc2de44f186c6007c2fc85f10b8a17042af84ef8ba613b61c18c3e89d33bb432c441382723d52202c05b185e32646438ccf036a0b3c0e883a70cda1c8c3498cb104210f0e3138629010e061407680e5003e060402d808307de162463a8bfb183e04e4167812b0cda1c8c32f80bb01a231321dac1510c4e18a4043818501da039402d8c9919de0e9c0408ed10cda1c8c32f83b501750ede3138629010e06140728151185e404c64382cf1ec60ed60688c6686df007c7bf42458be217e41b18563192a0dbc12243a780b630bc60983a7190d0ece0da8c2f184a0ea62c48c1e874f0b3c635436f993214ec63a4245993231d460f862f059e28f20b2c44f1ff105460da81b91859007e069801e81573c0c366401f9d7a02ac00f86270c5205440b2824505f229c453a85b318ce0c6e1978a4a848b02ac0b28ed106de189c32483c1194e3a0c1f98cae82cb0544055831b048a0194149828d02ca0e9c64f83eb19410e9e2e08165003e189c31482f90ef229c43de83a9018e102c52d424582a202ac05b80b900b601a43138245074e3f8463b8ca7193e13f46288457089630847cd80eb1fee199c336873f0e46191c349806b1e7a00f429983c2874f007c18ecfa904b9091618d81510156189c1f583f1048a329c65084f91cba1012122c0ab07e20fac1b7801f05f20c7412283b2863b08f4313862919aa3b8c1348be104b6255218dc15106de007c31385fd0be218a465186a305f231fc61382cf05be27ca12eca291fa50546055836f003e189c2fe85f102a23b440f683f307de400c0448fa504ba32bc7df8e8305be328413ec32f1fa509763138f3283db17f42f883c1193202247d28c6702df0cbc16b8fd282a302ac0748c8902a23dd41d283ed063a32520a8c3f111d20c6c64a40e9a04218f447840ab9d7a0dbc00f807f00b6189c78081511f623fb405d865b0e8219cc34d86db03da09f412e80e919460f0464f8e8319421fcc2c483b7076a003c00883c502de090c0c3825704b62f5406f80aa81d33fb4780807f0c4e18a417c87bd02e605c41d3800d01d203ac0c3824104ae096c12c8f5b2016104a12ec27d03da0dbc780807f00b605447d88fed0176196c3a086db0cb21cfc328801f0c4e097465183c1197e32840458ee309d22f5212ec27d03da0dbc780807f00b605447d88fed0176197439886cf0cb61d0436d869b0ce6007c313862905f229c453a87bd02e605c4007800d01d2061c120825704b609641d3841319a216bc54a825c8827304c5f48c7300a2227a1d3c6290c4e29d453885d919ce338213ec1ed1e0201fc02d81511f623fb405d86590e7e1a8400f827d19310cde0328fa684fb32247f6862706562af455f85a7053507b6780807f00b6) (ReplayFast.packedGroup 6 0x5ae0268251063a0c6c1d380dd008a13a40d8807f01ae017c13a83ef0176196439f86a10d021014197806302d601d409a81c91f8613fc2e3841482d70fbc02f81b100fe337c2e7816a89d31014677431d803e189c5dc8ba11cd22ecc197862f157d094631581a104a20c6e2028c6084a30cbc128840517c20a460c58585119109463138cef17d212a40c588c482d30134148816d00c605a404286388483174467941698c5618a413481a104a213a40b482750c4e13e427e84ff048109461348c4d17a20cbc0c588a10b2623220b6c01f0c522ee45d28ba10b120be45314169809a05a418e83b7063609d40b68039190901360268089051218a4128825503aa09b40118257047a03a413a81b100fe172c31cc0dd018d172e00f8ba317423d6402f8567865e3b5a274cc4b20462f3a1e1c269003e159c5d2431d89d20e9a0f6c57b00ed05a663a84e9076501362fe85f10c52013464782f905ae05a419589ee82e3189c3148a4b14b2007c5d680630c56335427384e1149229340b88514838f323c314902a809b07b413a81b100fe007c3138629063a2e8c63a8c4b00c6038417c832f01ae1edc5298a4b075a12a405d8c850cb213e439f84ff0d02071c0e48189031604d45fc8bcf009a01d218ec1ed04ea06c403f862700be13a427c84fd09fe144412083c305f2074418e85cb18be0cac3148a530756291c1ec840718aa16f41c8837918ca151c62b45cb80be18a419780d714a60eac1d68a47080e406c2de44f1812a2e6a1e1c62709f2144427f82750c523134649832f01ae0c741e18a5307560eb4523869d07b232341bc8c8a878706c403f85fd0be2059c0e386870e46197c05d83ad1f310906225805f036201fc315862904d2068427882f903a20f0c2e58bc904b6033c4ab8241075a3bfa2e5c2f9078618a419780d71fde294c12d83ad0825159e00f86291742408c5ca44f1836201fc3138bd1189a062c067832f09df071c46488c50d0e0eb47cf44ed8cbe02ea274c05f04ea06c403f8629076e13b417c831d0952318419780d714a60eb405d865f0e461b1427444ed811a0fdc807831c876f18ac314826903420edc17c83c3095231848118be08787189c3148a4b12aa0cbc12d8bc8876f189c5e88c4d192a062c19784a911890c6e00f86270c522e945d08e6905f20c6a1d3c405190907b61e18c7505f20e9c031862b0c4e18a40f68c4b01ba01141978a4b09520edc64244e985923f42209c09517811016254831c87870e9c03182750c56189c0f680dd008a05b41dbc4f909fa146c0b8c49900e905b606e805f036201fc1d982f903a20edc32d87410ce61a6c12082571e8a061c0b8816d01d6401a1dbc3b518b6337c06b8fba876b0f8c7af43b38c56145c3138c4d192a324419784a90a0a2ae20f6c5fd0be20b7c0f643a784ea06c403f801f17462ebc5d2805f01b60f8c05d865f0e461b140d8801f17420cbc7e882cf17350dbe2ea8ce117d233cc1e3856684c716247db40398952334401c42458a3613da0f6c62b0c520f740d0824505f2052413182cf18fe312c0f68bce84c718a460c8c2703da2f02122cc91189a31d45e88c1f078e062c16788b083db062c1e388ba8293189c31489f713e60eac4f840939e8e024a09cc8ad062222e206fc4ed187900e6677862b0a2e3384313862905f23344536850518cd007e75e801f0c4e18a401c8c37010e06140178fa1003e00e46108c370c4e18a4043818501da2ffc09c80d31f0e060404180df18ee3ec46448fed0b120f040a8814902cb016c769415187d60a4c64f40df8072308406f81498352314206fc039003e308461b86270c52021c0c280ed17fe04e40698f550c8e1cfc333865904e6020c072805b017604b41f6844b09fa329a01cc0390c4e3a0c00f86df005e0cf47608c3906fa30ea01cc01f0302037c0a88fb10766037c0a88fb106de189c3148087030a03b4069801f03023f1c0a4805b00d205947678cc3184a301c6478039027202040f680bb1da216cc66a84fd1f7e115c197815b10c507b602d84e882cb037c0a88fb106de189c3148087030a03b4069801f03023f1c02d806901060ea40b280bb1e860fb41f783ad182633bc09c84fd08ae319c0ad832f10b1059600f81811f620ea402d86590e7e191c0f6858902ca2fea0f6c6590e7e191c02d8c1302cb00e4131415189de037c7ef81510c4e18a4043818501da034c33080df1fbe05240a885fd0be20b7c00f818102ca08f412283ef075a07b2122c2bf0106189c3148087030a03b407280d300b602ec32c865d0e7e1cc4323866b074e09147e48c1d17f2098e09c806a848b020c02d80bb0cba1cc434886590e7e1a843288257003e060414b8ed70b4a28a476d820f075600140e682cf0126306c1318bc082cb189c3148087030a03b4072802f00420f0c2024151803e31141b78c3d1866020c1f7863901a6022400f818100b618a405d865d0e621a4460a82cf197a082c2d281cb0b95052606f801f030205447d880d307660dbc3138fc706c63d0c0b28a7b0c4e18a4043818501ca3f1c00f818100b6020c1d480bb0cba1cc433584fd08960524096416586de189c3148087030a03b407283631e86007c0c0805b048a020c05d865d0e6219ac1d481650b12404c7fc8c1282cb016c5fd816519290ea61d48c2e848b016c6478c25180e)))) (q (q (ReplayFast.packedGroup 6 0xafc7d2825705be3b5c1d6827c82d73ec403087cf18460a4c1d44169803e3d645cd8ba1036a0cbc0b48b9901ce04dc00f8b9b00ba020c3138ef1030e070c34286870e621c8c335865f025a02ec22583ed09fa2eca0b4c01f174a06645ca826904b6161c7c5414981ae020c1da85071dfa196206fc0e7026e04aa04ac09504b901de0318076819f011c043862b0c4e18a40c1409587560254165814913f5025660e8c19065a0b244fd404d80ba017c60e4039809a3ec401c80de80eb096447c4039809a3ec478b8065003e00e45d38ca1191201d41e08589012a03840678077008e012402281a304ce097c5e288a2819f0f047d88c89003e2e9c118822d0bae32ac63682670b9a09644c14095807232840268fb119123c5c03a83c10b1231442ec8ca30b9e0cc456b407598a2035c0d3801f174e3ec47f6828d0526054464f80610d4617042e385d319560dec64e804b1cca08b47f54039809a3ec4032801f0c5200e45d68c59191e071c19782f9008a037452c8a5302e201d466c85a70b5e295452881ed0bad01d60228fb100ca0a3414986a30b8205bc731822d04cd00e60268fb100ca17f42f8862902da094c01c80e100ea0be418e8077045a099c16c816b18ce31cc12c8fee80f3074c0ff407581c206c47d88fed1e2e019464c8c4d07de035c1978075008a01dc118822d0bae325c2e687d51fd501d6626862b03420a445e8403984a601340b681b11f623fb40328039012a0be418e8079046208b4133824502d2033c06e807482d30f8c1f78ce080eb18ac04280a91e8a0f6c0cf833b00ea04541af40cf809a3ec4129809505f218ac313862907ba033c3dd87bf07561ee2067c04d1f6205b403c822d04ce08c4129809505f206c47f68f170412033c10d816b048205a2122c2670be20c7478b85f91e8615641e1820901ba3d14315819f0c4e17c42fd807502ae119c12242098c560f741b780cf0b12082203cc04d02da3ec4129809505f20c7401c80650c56189c27e84f90a36126403c40958bb232646268c91065e173c2c28ad680730ecc01c82f918c20cbc04a4253809a05b40d88fb11fda3c5c032828d0526094c2e085c50b8e098c18d82f9063a398c10d822d04ba099c1e183d902de033e1db80d7019e2f220b7c0e102de01d21ecc3eb075a32b21e1c62900c23c843db416f81c218ac31385f10bf602147a280a9033e101c0ab816e876f097c7a8431d8c56189c3148047008a068c0258bc507be22f446083ab11750c6e62688f1191a035c030831a84c70a340708fb100ca0edc04280c684a71a8c026416d9f62007c3138629174a2e841e182f902da0cbc146829314a6292c35185c117560eac2e98a47176e0f641bd8ba882df119c27b404d809a30cc02f8c3d010630dc13a81810c5230c40d5832f01ae05bc7bf8c4501120fbc05d86590e7e1a8476b8fc304ae1694638825282df30dc61981810bfa17c413183ad02dd098e06b81ab01060c742e38262863b035c0d5805f063702ec32c873f0d423f0a131c05f0b8216f414485331fc909460258e5e809b013463b827300be328403f862718a2069c06b82510782192405d86590e7e1a04350826306620a6c2e784f909fe29740a981c884c731440d3807f01ae31dc02f82730c9202ec32c873f0d420f04650801f174e189c65384a904c6038418d8e6b18da07341988edb0536169455e431b878217e42f885d70ab632ac2e68cd284c7329c1e08c510c56189c2ec8ca30a2e14142e78b4284a3314406b81a718ee09cc02f807f06621014653826304a202ec1f58c9f063607442d6431b803e2e9c65180e104e6017c18d85c70639094606b82730cb21cfc350829b0b8e09442e082891911098e62880d7076a196432e873f0e621a8436782630535101603f86270c520fb42548ed70f8a292c55e8257047e395c64443a78512171218ec0d7034e007c5d3862709f213f427f8a5d089630840758141025a199c39f86810d42071414b81870316095c7a28bd486370fdc0d3805f0c4e16f427c853314ba13f4106844b18421a5407581410e0619bc09642518cba1cc4348825084c70f8c31385c70ba216f465585330a8e13f464f844b1e750946139805f0b8e16f42998f3c829305241878a1282d718a417c826282d318a46488bdb05f2096c1958952812b189c3148a4b14a612a42c48cee809b013413a81b100fe007c3138095175a31f466c8c5900be0cbc06b816919aa05ac27c82510d0e1c8c32f86a7017616a47e1416b98b2035c03f862b0c4e2f640d0818b119a232427c85b309fe3bd20b4c01f175a018c62c8cd9036201fc31586270c523b4431780bb157e296432c81670e7e233434081a30342070c06e8f38812b01340b4816b012a0c6c1958c670bfa17c416f85851f390c6e13a81b100fe007c313832f01ae0c6c6438ba31ece13e412886870e46197c05d805d18390c6e06b832f036201fc313805f06360fbc05d86590e7e1a0418e825109f10c7606b83ef003e189c27e844b09e10c6e02f80d7065e06c400f8627177213e427e844b04a21a14398866b185e03ac380425189fe037402280631e72072204ac2750c56189c0d084f909fa13fc22582511896319c7df8bc9019e025460c4251836201fc19780d706362f3c0c5876d04a10c6e0d8807f00be09440c58be907de104a128c62709dd) (q (ReplayFast.packedGroup 6 0x18b23eac4cf04c51f3e076817c8f8b0a1c19347bf8846098a3dec3431ce90d86029835c86b70d6c00e83608f77138428547b98992108c18247b7854e0c223c4c42304bd1de618782fc8edb189c3164747814606923a1c2a704b91d06310846a8e7f0a943964739884209f2398c42106091cbe15282c28e5b188416c472989ba0b12392c4cd0e491c9e310849708c91c960bc82c4895f1384257472388321c8675386f88e3f07d4348471d890a10dc07c81a48e33108c14947118e22203a38ac5e70c591c462c787fc8e1b0454182470b82020652381c2ff0e031adc33c46fd85420bfa379c1d5049d064e0df81928de3103406344b1883212c2374c28706020ca2369c05f0da63cfc76f8f410dbb002410646db81060fbc27746d989960afa33fc1c30cfe023a367c3bf1dc20cf473746cd807e017406686c901be1b2e78a86508d93063c04746c784ea0cbc18b46c584ea0cbc37180cf062d1afe26981a48d6b01140534241896e0902359c0c10b811ac6165812a8d5f03cc153817c848709640e782428cbf014c32f469d8bde18b234dc6090c591a6626a8eb68d2b135c3164347868e0d1430242479dba091a348c2a515e11a2e1f384ee8d0f134c3164129824a04a40778af08cff194c341467b809201da339c33f06bd19b619d8e728cd73bac10743b39cf20eca333c2730a6e1734740820c8ccb113c0994661851e170a32fc43f06bd19762258533026d090e1388f570485196e14783268cb3037403b434185ee0c820b5c08104b2073c0b5433f86820cfc302464b80d63b9c1ba464989821422320c0491e110b7609e837485ab0b542fb82dc8c7f035c77c416b84e205aa049c07d012518f602f8eda8c77017c65e4639808e3c22234c11708d117e613a8fc28bd3020c65f45e587da3cda2e5c6291d11037e0d480de8b5b06a47fb45a983523f3a035c05b00d5082e02f820a84870204121417380fe05ca047c07d011d0dae030836a8423017c108420d80be0832107c05f041d04ce02e8132825b0174096412f80ba04ba098c05d026104ae02e812a8763020c1d8409180fa0242123c081048d168639c872c8b0f1ce437845858e8619ea1d7c731075d13c639886b089df1cfc7f944e98e7e1c82262c6cb0d7d130e365867e89831c3438544bf8e1a1bf225ec70d0de5112638686e8888f1c9c38e44458e4e1c62221c7270db111063938710876f1d1c1db44138e8e1c521dac6c907691016381872487b31c0c35a43c38e461aca1e0c7230d0d0ef639785e4876f1ca42f243b58e3e1682009c64100250ece31f8012875f18ec00941b185f206c413d83168753017c65a437581d60174785407381ba0114039437381123a4a1b8c0891d2902b604280ac8153021405442c38c120b0a1b7c0651c95088e0328222863b022c1de422b80ca08aa113c065044d0896032822484530194114425581120952126c0890499093e044824e8637022472a43078c520c1a182c60708850b1631384be8583189c26042bf8c4e130a149c627097901ee031807a814f021405340a5810a0292148c607089109f6303844484c7181c220425f8c0e111a12ec6090581094e30482c4848b18a41824241810e39120bfc08702fd05f6043817c847f189c262420980ce0dca101c6091ced07b61a18e72838f038473541a380ca390200fc01f1761066600f8ba0830b007c5ca4183803e2e720c0c01f174d05c600f8bb682df011406e8f0882db0a3c063416b8d32090a0b4c27501ae0cbc14a404d859201320a8c021005e0dc209bc06706e9040e79286c281d313e427d84290985033e38186c68177034c7ec404d84fe017c0d88fd1009a3b6204ac2cd1dd1013634887310d85010e36486dc8073007c2fe85f10c5200e40b182d90302010c5d68ca1184a3f04031832b13de02547d88c8f047e01341348267008a03747834095808631640218c7d0bfa17c401c82d9184a3f04650832b140e18a44f787a7036a017413a81630302035c04a8c8f057e095c79185b301d2336204aced9047e3c42026c6291296252418789508087020c01c81630bfa17c416c8181009a040c0218c2118a201740d4809518ee3ec41168fed191231b42c482590782054479140958662058c61081a900ba020c0c086270c520b3413989fd13de0eb47918257047e0afc6444043820600e4026808302c617f42f882d9030209741d680431f6208b47f680951d8206d47f681630bfa17c416c818101ca03b405d8c4717e60cac16586ae817706d402e82cb017502560418c1902da0cbc0b54043807217f42f882d90206013404a8042817718a406b832f1dae02ec4f7865d047e1cc45fd866b01bd02560b18181012a033c043862b0bd2189c2fe86291de2061401680ed034a0b040518202820700e40268039019e018c043862b0c4e18a4778818501da3b0c0d2404d8bfa17c416c801f174e2e6c0b4832b05962412021c5fd0be20b7c0418163020609741d683af009a09d40b680870c4e18a40c280e501da04dc6258c4717e60b3c0e680430416004c7d18694826f189c3148087030a03b47788187036a09d402680d7065e02ec76b865904ae1cfc15f8681038604dc5fa825917f505b660c8c1b0356035c1978ed704ae096415f8c1e82d3020c0b18103010e007c2fe85f1174e2e6c13a805d036a3d645d08169065e) (ReplayFast.packedGroup 6 0x2c5a625cb1f188b165458a47e5936e163c4dc479b811605ec12580330fca163c3f046ad9b02363c2828d948a0302340b1823d0a021e6c016802102f603b412a890305120a1421986ad188a16342c785d911c1311646f85950bb223aa356c1010e1619f433c86ad0dca1adc21b84390bc60af417f852f05aa311417089f48f37049c3cd4c45949e231c621c101187f0a84381819497b30bb4405479b8c4e18b43cd817c93e30b8c501481585da2b22402cb8b0b2a2de23cdc08b0f351ffe3ff858d0b1e20123ffc7ff0b2a20524c8c2890b811e6e125803317b210cc6228cda8a03189c3cd802d02f609541448c4a886711b44c885010a0e27c42198d829323310c70a85031bbd1de63d187790c1a184c30582df13211e6e61f879b18951de63cb87a30c4a1cd435c8c4d0b1e264c3bc89de989b26543bc89e88f4727742c789e68f2f26942c789a08f2b1e5c3d182e70f29312e2ec8c40988f29ac1738990988b31742828ce28f370a24045862d0f36314c2828cba987f022c61f817d04921e6e3cd80c6988710cc6c885031afd310662089d90b1a276a620c5950b1e27923cdc3550f3530fe659862c987b1e6c2c7879e917b036c45e41e1892e078231cc0d71e0902ee13980ba8953038431c41b3836612a253ac60714e91b2601f86c88d6306d435845f981ae17e22f4c3eb0bd1179603085e497ab00fc5ea4ba789b22e9a4a4c28d12911866188861881bf017406f4c3b818a00943138ee100ca3c3c01c4659808a196218dc285063530e602a835c986f15ec73a4c3582f230ce1628603061130c603f80810df930be14480c6985b074c1134c27859a307a612c60305b5308e1538306984309640b44c1f839a082a3ccc1d10f312bde02881268edf1dbc57b85970b2a2baa57bc76f16ee166c57b476f8b1a1dba60ec4cf060915e630d86110c2e2e222b7c5750ade15e45b94c1b8c420b6a60cc5791279023e01b808e896f03d425b4c159dd604c2609c1cd04fe082a35ac0dd0d69303e21182c4980f148c0194c058c1a39243184bff86120ca25fdc5471ce90dce0ec837297f309fc164863a811f032c047806a97eb12e427c447b9f7205ca23ac47508f612045874ab98a762ae25f9c4d903492fb626a825e97d3106421a4be5839a2d3a5f0c18713dd2f6e25c817e97b3019c2f686070bce11ac24e45138a2618b233fc1a901ae23c232ac2c70dd11946066867e875f112c2d64207807e01f407381a917aa033432a86511e4a0ebc277820702552f5e26583dc97ab063c066809092a325443f84bd19a16343c1bb8d0c979f0ddc6824bc9859e16a25e2c5f308d51916322862481a7034c13984ef11e2191c001806a9783074431e427984f23d320f0c62103c12ee60a081a903912ede01280150c0e0d7a368c6d11e7e39e47a0800702591fee2b885770ff52ece2ff85f308cd15863048e588abb15842f9855c976313543984baf9a522eb60d48d249757002c1b54ba98c1a18c25d3c0a307c127f60d789fc974b0aec2984ba389961a6a5cdc06317352e860a38cfc973705345cd814b173b04fc67b4b9b829a018c5ccccfd027633e20a6c14f029a050c6b74b9584223bac0994769887a18b2324c6350c921d323a9c7690ea52e1615682de96b713243164b5989b204925a9c0651d692d4620b8ead0a121bb438246c783561b1a5a7c2730c7902560a18094968717fc30181e2957f073455cc28104192a560258ecc9513153450348c181821712438c1ab065a3bda25bc4b71d7d12a62548172904b06bc0758132869710ac1a586048f3309e4108476f8b22163c57647619182031a07ec34b063903ee07e80fb104a03fc46840fb81f6040443840fd907e229c07e89b68ea71d4c3b081010eb91da63cc876901fe1dba3ccc0fd01f61e62543c6290c5929ee307862494eb1084539c6210c0929c63108a6c94df134c28b4a6d88520a4c3de846a94d7183431244ab89c212aa531c0a304d1294607e8a5080270f64009418d89a2063252ece470c65295604580850056005c52a4a5b877a112421a43ab875638fa52cc4d907b929561af83de9007133c24a8730831b022c042840707b9062604488030312062c0c68d7a8313200c04280891a5e06246ab4a498116021c2648a4894a3105c23a84369493108c15f4803810a02240438d491b8e063c6bb4791810a0224134478f810a0224134878f0f221674401478f8b1e164c3c74a47810a021c5248a471afa06346ac4a4994923722526c41507b9292e27084ac949335e40c78d4a948f06240c58d30947b0a140ec822483c310841318e6708cd077e0ef81e10c0928a637b87070a15284e04082710dc5281e0e9822f044927f607588f093ef020c1f684ee93e7045c12949f193e214042838de293e338642828de093df0c040be4957805e231472181248e8b1d1439949559206031c043830892a7147428f8a32828b34ec0a28d2492a3019c23149498aaa08aa047cfaf011d240e0448287018d240607380eb1a4d23c602e8cb891d3015401948c58a42187c30248c1813609a245ec5cf053522ee22b8208917306a4793813086e30c041b848b189b21d1a456c901120615cc47e48a38596368a450c41708de10da44fc41708de13947548436912f11bc2728f8910b3142c407c4c10e991ff6089825c8fe7046c12e47ef899e))) (q (q (ReplayFast.packedGroup 6 0x176420383cd1dc229e4017801d09c20d540938d888df7059c2588e9d0df9131637a8b5685ff0a2439142fd88c201645cf823d074a1f943b5858f1326272c45389df02ce12c437d86ff088e13142c582fd05fe3e144eb830b053e263430f82d68ed726544e688a90ed6059c37f84c5189a1e5a3b5c995139a22a40b384b08e4709540188ee08deb0bb455e46338622263a2e4c2e713151186547824900b23a0c1d285c108c115ce176809288c315cc26886291ca218b42f785e70bd631042e4858d0ef2314411e88d90202163c2308b7f1696106421b86e70892111c39e858b14d62dc42b2855888c311b42398461166517266258723100a2e5c728810118861ffc30684190b2a1dac21b86e10892391c37a873d096229ac0b185c9060e0c2c319476b88da11cc2308b308e472e2c1768ad68ae731042b98c5116c616343b581010ef2163c2428b7f0e462d2a2b9cc4b114a23ac5c688d711de23b42b988de971b04042ca880516921c845bd48eb971a2d544758b8b0e4312ac20c84850e4115ce30684850ae6300a0cbc1bf032d1c8e39184aa988716545a44b1f8b1e272a475c8eb02022c7a601c6250832300a255c419095530de20c84ab090a3a645354c29886a11441bb8508982f00cc15a8c11885a1812606c9cd13a6279c4f48419090a12ac74d8434981701541af4c0998122daa547c24b00b23b8400e802501162a3c100879b081617642ee857b074d30262708b56951f016477080250492022c547826c98073a642554c0185da25025fec2ed15512fde2c78aa69583163c5604bf1880e1b3a5f5c58f13a12e6e81383e0951f026c063405982ee01623a3ca8f0b2a29fa0bbc17709962faa0bbc08b07722fc405184cb02ee3f545cd826d00a21d1a5f8c4cb02f22fae72d82c48b4316842c54b9397262c625f1c3690a79162e28f85af0b152f76272850a979b0c3c54145838b0618c25dfc3551d19016602c876c976b112439e8a6a8ac739cc2b14b9b84aa0314019476d89960b142f6876c8ef3163c3bc4b338b1e16345994b9385da2a9a51bcacd05c228da4f8c2ed13e12db61768ab2903320645674b6985da2ada4f7c2db064d1d76093803300c62e6c3ae48b985ce263202cc2df00b122b61768b7c90330bb45c047f785da206216fc8b90fee22b4439862709962e7c5b4808b113627bc4c8862d0bde179c16f8b6d0b1e23645da8b93020231425dac58d16fd2db638a87ff16da2e4c0808c44972730345fe862f18212db65478a3f163e0c540808bfc8fff2dec2ca8b8c8fef0ee40458b6d0ffe092c0bd84cb0fed2db6265871b880e145a2d0c5a10e3522e645c8c4116d3101c0be802d04aa0a242ec48b989960ee4045817b049630f43fbc79b0066102404d8bb68fa3102c5db450196d607561768ac280b3075428080590116226c4f784cb07721f441e687f7115a21cc45c858f16ca25461768ac091732c3446d8b6d16c229e4561810106aa0c3c6c347d1915a1f42452cb610b2a2da23e8c35f07c11f2602e88b88ebb05643ae47798b1a2df2049c58f01251d4e236848508de254238ac8df0b2a23aa356c06302b61d4c35643038f92163c3e841d58a0212ec26583b90c4e022c1e28059115a0c0c1e687790e2a03ee44d89ef115a21cc3f28415173e189c12b862d114a39cc24e826d03aa095414485d7038e2e4c0ad80fa91572a9c2c78aa88ef301644568303079a140426583b90c4e0f1438a80fe840f0b8c50040ff913610544568873011627bc25d86270ef2120c5cf86270c5a2294739849d196e302c5ee8cc71902338c6148c5d01fe018419a83f1040d2296235826d03aa080412a8c3717691de611e8797173e058c31684830bde0b7c3bc81bf11562294453830f06aa326a3bcc5ef18a6313c60b8c49059e1de4295898c976b0a242eb4b9f83b20a1412a4b9791b2165446f4b9397762fac02e8bbe915b00640be489b81820954016817c90e703b4093456785ce263a181c50109960f841dc835e81f721cc2c780fa8373056424f40938b1a2b2a02cc50109960ee4313808b078a095c0bd83030602092c31680590f3600cc0648035176e0f34070840b04da264402881f70b02024c4568b970ace06e45c9818f11352e4e6298395173d06e65e98b9317be06e45f34b97981a2ff45cb8c11037306e402d828307ea17347a8409398c632a46758be3176a33c40d6827500b60fd40494bb787c2015413645678202159c46cc58d0ed7163c470456791be15dc47640598bce0f1400a8065024e0b7c46c83cd187a159c033806500c601645db8bbf02021dcc171876a977f30345fe8c0117ee300c5cb81b9008209fc1f880cb01252ede0328bd317762efc5e68101059e1daa46ccbb707c1159e3f482e30f51140626583b9011a0f541e880a1013614042b347f98fee2fc43fc88d90e1619e42c786b70dfa29da5b1c58d0b1e2d8a2b3c08b0c4e095c31687030f361fdc2b38bf19616163c586456782c61c0c11e87f90ace040446cc58f11b1159e4f780c704de0a2414287cf18222fdc6068c0917fa2fc41fa805f0372036c2b347f991b6310c53c47f793a2163c4e9479b8492031a381c7f70b1e1fe2280c08d0a021e6c3f2808b02c608f43818c5118ab176414482550046031a381ca6711a62aa41508703032527be14389ef0042031a628c58d0b1e) (ReplayFast.packedGroup 6 0xae62418355086909ae3148e58802b03ec15c8817002a18cc02cc4d10a2d005615c80fb077e101c02c8015174e028c19e8c0b04d51c862d786150c610ae607d881d0ff21c0c3cd83a50b1e208415c85838b2625d215cc4190c1a12ac2708721097e0ae43a68583077920862c989708d7b086c35e47718b1e1dc240ec0fb077e005402c8a62902f101c1df480796f616744c348018b3a251a3ffc48514551fe62c785931301026e156809a8fef0bb448b47e797ca34b23edc4e50c611f4628f85af17c51f063e085930b3a2c523e0c9690f4b163c4b544bd898212f42248617082e139461447a1855a1e5630f82da81f703ec3b687950f421e8e5bc859d13091c2e2ce870a8f4320543cfc2ed0b3a25723cec62108c91e5607d87950f37163c3cbc59312fd1e562c780fb0eda0bb43b8c59312b11db638189470b3a27623b0c37317091c0e2c787028ebb0fdc2d185d48ea70b9c4d047518b4617623a7c2ed118d1c2e171894e8e07164c4a247018c661ab235ec61f17091ab6356859d0b36258a356c97b0b3e2baa33ec633130a167c57c46338b22163c2c989608bdb0bb44d445a185c228ba2b9c3d716f1111e2238ac88ad316442c78aee87a3163c1e842fd93e20bf225dc2e1142112be1768918886726ac2c889d8879f0bb456340ff85da2a6a07dc0ff01f60f3c2c78433088f166c54e44338b1e0bb41ebc59b15f10f3e07f80fb079e2b241e9c2ed16f10f3e1e783d18b222a6a1e7c2ed0b222bba17fc57713b10b7e31482ad118903fe07d80fe849318cc4f440ff81fe075e4ec859b135906e61a1831c81ff16442c789aa81f7132c02c8c35002b016400a862904d20f5c3168ee10bde00bc04dc17f0611005602c84cb011603fc04d8569011601642658c3301fe12ec07d801500ce0314439826907a21c0c0eb8245064e1d043a981b883af132c314869c8373018c0dc86ac81f7022c02c84cb186605ec1dc80fa81ff101c54385ef0bce091407f8065018a27ba07fc1770ec1026e265805918660ee4045809b01fe07562c789b681f71d8407d826704d2075c1e8824502ef0a3c2ec40ff811601641dc84cb1866026c5f584cb00b230cc0bd83b9011603fc01180150eb903fe02c808b0772132c619817b01fe091404d81630ec2099c134828f063e2bdc04683d507a2176c21985650f2e05dc0c9858f114d05de33e8737188e1e8a07fc2b3055a1e5407dc033014209a204dc79f02f6099c13480a1006607bc47f405981f6026c2d0805901f6075404d405981f6026c051805900fe01f407f82ff0ae6098475f8d4b1aaa354c31787a5103a1af441040ff81f612bc04d40fb82ee026e07d805901361d3c1e940fb81f6016404d83d3088e0f3a07dc249047a016403f809b00fa1fe416f83d1079a132c1dc83c50c4e022c31685ed0bce2f0c07f80fa87a701fc03e87a10ee21f9c3e0870b0e0230c216fc05905be0f4c3a7c58f0b1a201a1e9c8170b2a200216fc09b0996022c16f43cf8b1e1e7216fc6270c5a17b4162889b18a9092616f876c813718a402c807f00fa026c1e783d10ea22f0c316409b8ea21d3c741805907a60924770809b1eb90f4e03f807d07ae0f4c6a78d5106ee35323a8c74f0ae61d3c0bf42498e9e40bc1248f288e9f1db4180817b09960ee4125805900fa022c3a883d1150e2f7c5e9874f00661e6c3e88991178e2f9c197862f0fb51d463b6817b09960ee4125805901161fdc3a7c74f0b1e1d423fbc03301422eda391c0c10e451f962b889388ed713543038a86821b022c7218263060a0cf408680328e8f081c51b471d98022b6238ac1bf104d1bd62858e8f0c49172638a8ad888c3139459342fd8ace26920d0cc3d06061fdc2c78bd880b3016417e84d9014611840d045a1814613640d0c5731d7e06822b9c02f1dc115a62d085c91641118617e8059151e0752204c2ed05de215a0eac40903aa15cc230420785da081a204c77903ab11844028bfd08c2201412480a3205e022c1d286f50ad207542048a6e8ad315a43ff471b95920b9c51946f5900a1bd4230471585d6225237dc42b006512be12484ae8d7b163c35dc2ed159d17262c78b188b430bb445544098812031a262c8b9134112c62e4899e895f022c7708025067a409c5d344618492028c3f28c3d08c212bc2c78c4113be277430684c50961162e178883e8ad3106426c84ab0df21b9438e44c5874a168c5f889d10956138425f874d0c6112be61e824913b212bc62084b18146136404585d9079a2e6a257c0a3074a17045f883551819118658f89cc85fb0164230823d074a0bf422384af0962163c2c68b1711c21bec54044b18b1e16345a544af80b2118417e8447095e1c54223823d074a1d1c0b386fd0d7a12fc2588c4a895f016423082fd088e310c5aa444785fe2e7c741823d074a12bc2c784c50ad2299458d88d102ce1bf435d84470b162c4c2ae857b124915a625783a5047a163c26282ff173e3a0c20c856911ca22fc15085a111ba15742bd889c8b43147c30a85a08ad30e9411e858f02021bec17f83a5150a2a0c3908f9314ed13165a682ed157512be11e83a5098a15a45338b2311a6059c37e86bd097e12bc58686ff89a21c6a2b4c4c505fe2e7c741823d074a1bfc46f88ed11de1dac2b285690aba239a3b5c5d9080e30dc46d46ff874a040437d8a9314fe)) (q (ReplayFast.packedGroup 6 0x187c5a94af99d56080245ec277117902ee16680ba94cf15ec53349478146251a364c0cd0d911efe26487be95df189c6678ebd1d0600e24abc03112ad2bae02e8f1a8d8b06ac362463f84e618fa368c05d0da12b161648c12955f1a4c326806b000a08324fec07f13f92a5e0fa823a952707d45784a8f941a2a062cd8a32909b280c178884c94f3126c60e4a7783ea080a539c1bf0a15215e42b84f3090e123458647458e8a29aa537ce7508cd27064db89c094cf16ec2ed41758bea17dc07b4105856600cc082817513d5299630f821b0ff1297606e80a8902b0cac1988dd88963205425847978c1a1e5a2a9c5530c0929660ab8238908f0c3c42348d78c3e157a45fc8bf11ad23865cf855b0b760952356c6ad11c22d124f8c9f115bd295e215834c949b0ab460d46f98c421be243ac57910e9292e0e98c1a918b0a944624837890e20da184c08701120c22517c08b145d28de08981a4858310a453940e981d20b02517c33d0065285614382548dbf1b7c01c43bb86920eea508c60304b922fe24688be8f2f15e43cb49ff98361cb4145822493f30a3c2e249f1952e0c3452249ef854a29ca41ac2f1106927ae21680f693b310442ee499f8c3e26dc302495592aa267a15ac48d056927063108c10937f042c01949bd85520aac01949b7855e26da472c065018a2392150c2a114b526de1588032936b17142ed49a99d7600e2069c05f01a5267e52b83151409264e1fe850c91c3139459448b991c222e42478b0e91bf107c2738eac91a32344176888490f721ec24388de93171e74231842b1ce926160518a5892e3044c12948d98c060b5a46bc8d9143522164418aad09062b12441c48711ad21ee592848316dd214e186885290f321e444184e710f5220644284df11012556188830f13f103be07780f10c09251e26c83de91e7133414948e5864a0b5243ac60f1675201e4c28aae9003120443a4489900e1224400486d890e124c43648778b1e215e243847d160920de23e8aa2900f2c2423f8876900311c443f47fd9b6634041c18db08f2f185459c479381820c9a38ec71d13cd1c2e20689548e0708e432082368c6715ac5c3458b8c521a6a2c1c2ed13d513164c38af0813316743c940238132160c2c58099098a2de458a8b7b0e161c0c5198633055a008a381c099098a2de45bd8b150f2e02642628b7911ca1c0a385c099098a2de45bd8b150e1618ce5a486e50c651c2e38582ad098a02645bc88f30c651c2e04c84c516f22dec58a8a330e161e5e5a486e50e051c2e262809914662de44a3860311e61c0e17189d8898b1c2c04c84c50f2e1c2c04c87710b260bc441b82ed1d5e1c0a3cbc70b0132081c42b80990e16081c04c870b11e61e5c1738a17144a1b9451c4797954e2b3c3728aba898b0ab41538207840e1312385c7970133026415689830b1e1c2c04c858f054e20023d2c61d0c0a1e7e2908c0681331e7c04c858f0a011e7e04c858f13a6260c56182f10ff9178e23e89c0860f0d5c12f41798bc612b204cc0991306163c3cf40998f4a163c400402382f210a42668307049e0afc18f802300620c7404c89548f4b215c4c1880712e21e924c3c1f103f200ca4b8c8f30dca25c2403c58f100d261617689be930725ac4bb44bb89762a824bfc42b118925464a889d092f70bb44db497792fe164c5bc45a18b42275225dc4bb136125ce06d85cf04ee3d424b8c59d0b1e25ca4b5c59d0b1e26124aec59d0ee225723d2c59d0f49160e2c18b6092c7185c20f84e71e2618d204fc09f17e5256626e885990b218d23b5c76b0b1a164c2c7897c90f313842728878928f13ec392426b84d61c02479c17911e525161a38136927311b421b48ef89f211921e3c3511c2638441e38d5c91cb05e449c47fd8ffa221a3a5ca5d0dc11be621586048dcb138420c82a7090a1b9437c874b11ca3ac40b1830b18451b9637288ef086d24e615388f38b96080a477c0f904b91f1618487c5060d23ae1a88e8c91cf1cec222853e91cb106452548e1891222e246fc48d162123662418a2e91af123455248d191a2275424189bc91a3123424389b4917f121c50a48b99116120c43b48ab810a022c05e8a4c913b018c0b04873913a120c2468872914b38d46f985051c7111d644e8483091a21dc23a8b08913b2294243889c914b2c0423e8b0e913b11c4596487388ee2c2242bc11f04b90ad6249847d10f50ace15982b50065210677083de907f0cf418e482780ba3cc2410c3fd091a142240ec61f1f2d205e2738ba8902b168417182ed13fd1fe6739855e8f47139423c8c048ebb0ab43ae476b8ed616642ca897a8ed72ddc2ce89828ec30bbc42f446189c211822c5c6070b151d763b082448b43168456246ad89ce1384596458b89ae2a1a25fc58b13410e96178884081370ab404d80ed0611093e1848307050e093a00ac3a5002a1dac1df436185da0d82255c3fd0a110e461cb8391070a382a1d2c0150c0e132454340fb8992108c07d436185de216a07dc2630f720cf41b04015802a03ec58a881d0b3a25aa07dc58f01f507567488a6a81f700545c9801503a901660f488f2802b00541d280fb103a205c02c86ac874b005407d881d074a201c3fc87a309562d842ce89768957183425584e1090a30dc25f86f70aca1d3438386310eba14223fcc9730b3a2d22319c81513b1) (ReplayFast.packedGroup 6 0xbd41e186a683d3035c165832d0352086c0f48d2f06360bdc3638fbd0d4e15bc2fc41e980c209645cb836712b501661658d29065a07940d489050e5e3164118827511f61dec0f2806100b2245c0f482651e4628f41f985491a812416482823118b30dec69f4c2f85963492607c67b1a5514b66078e6083bb14b40ee4c0f803a01da5d8c78f181d2e561c68d328cd719ac0984b4f80c6215e0448c2e84231e3c063400d836a017416780091e823d8c7b7800d042100260038009172920fe41f8d2c8b6702040e88b4e837335041f983f507de34d469e8d3708ae34ec22b81b91d062ec4279887b0b66215c62bcb6b09062c8262ac5c70b9e105469c434184e209641a08fac98a723040b64c519e2a31441638d25028604c2628c36f034634d42a48c4d871234fa44dc301173d052603381488e47025469641498602240c0a48d3709721c8a0a4c30112060a1c0a48d3b08ae39cc01882548293017418081410292061c44d4c2788960a046278c4d0a6e34fc0e38c271a55313e3498e79059a04c2626c281059a083a625c00d041931262a68e74986b0b1c61a8d2497cb13bc004820a97a70bdc0c3817c84f7020413d8f409473144427d48f597420a3c6a048e9867e23a23f3c065177a2eec5ef806b1a5600d40e9803d00660cfc699451980c20f8c04180d906fe23d469d8d3d11ee2eb47a084ef1ede1a04350851908ba10047f3451987c6020c7438d2b0fce34d428c8d288fcf22ec299854d0fcd14667438d2b07c6020c3508519152a0ddc699451991ee08c451c8d2d1a820cc4562851917c923d604183811a7e23dc69480d907ca01840d686e309de3b7c47a48f784de09c413982771a5e34b46a081d904622f4a47acd290a0a06b404183771a660e0469f804b01b20f9434086a108ba3b347438231147234ac6968d41039a0cc45628273169e146614d8d310a66171c330445d826a115619881c883bb34bc695826504b223da0edcbbb177a00c40ee81db08aa07640f280e104ca076469782591a7634e4694850700622ef45dd8e7308ba146447a445588aa39ca623c1d3045a08920a3c1471a5a311c1c38cf4988f0dfc69c83791a663b141188385870a34fa0a3c14704e60b3460f86931cf22e646944c4586f234ca621cd3d089e349251cca39187b0e0c67a4c3786f634ca61ac13f06e92f060408bc09867025469247118102240c6974363850214ec1f985a3040a0d8c0e3855d0e2234a469280d703520b3431d483f850214ec6948d2506620b3445e8e7f041d0f361e6883e979b018c070878f02d92e861f583e51a6e34e40458b26817702ec6924acf845a01e251cc2770b9e036c11882331a5a34ac29d8abf1ede1a9445cc29b0d670cc469440fd87ca0fcc69c8d4102da03f420586b290df14ec19a83f306d5124e45c848709261234437499795e23aac0288124907720ec4cb82ef05d62a824cbc99705e226c240cc81913bd27c65e68acc90c728e4567830d1509214e4298a01062a293a429c311061e27d222ac45b08aa181222ec45d08be3ae2427c14d10a6218a0a6c14d109d05560aa8d110286367a0aac155174121ae4aa89f081a303447b448558aaa082241dc86b10760bb442a4c31827a04c2614c60903a608025ccc1a9089a04c23fbc7f711f9211e0258076867b0cf41af414d908e212202cc8fb00b2245a0a5c14d02962e62611c38d1c4506460df8190833b105c239843681d3189c045808701d106260428087033a02240c48cfa903717dc30085588eab086c11c4189811206246bd8d71027a1d523dbc58f103514b6695852d1a650c2615683088bcb022404387b68157179405581b2847f10a411f4c1d83ea25c236cc02f085e05f436c48cb8b2a232a609c1f504cd30467298530981f0a2c0634c0d8cb209a2585c8930b1e2252446cb1909062d92440c487091a2c2a43cc879110222325dbc0db176d1a5630386949817115c0f64c0781de00ca4e0c9c10065300e2658292978f2f1c5ef4c0188422d6e310846694bb181c3138b5a808b011452e4bfd8dbe0cf401c472788421c9a5f9c803099e1254029826297e33a2c20b8e9684bf135c12f4beb84fe083a46cc5f511b12f9e0d580d90cc52f8e1448254928724f42ba894297bf00ec03545c1851e17020a9c13f029e054c6834bd983be09325eac3870712365a5e9c54904492f1e7b6829483073bc40c14bc3878207225cec2a305f5052e0a5814d17392ede13b8ed511792ed6695816b1a5d2e6e0d48b9a974706a409f8b9b999204aa5cbc08104e2096476b4b9384e20a6a58dc2cd16352e360ec828504452e165af8b13090a2dca31ec00b0023004431e4b7f87ea0fa428449fb82de08d24c4cb7f13f60bb44c44b7f85ce0b8c4cb4b558236094a5a5cb55136e306a4b3cb4b12cd2dde10c80c696c726f4019810704b92d56290836d0abd292e20b8473176a10da4ffc2a5149627fa5a5c57712c12d2608f8eaa8c63183c2d78630918b18244624b4584360b5259dc1a3046d2cce3138ba28ae715a42b94b298a9a399a593c0e100c6031a365c089050a031a332c1b70cc9037e5ea86cb01bd2c8e070851108212c7e2648c0e8c37186c52d464b80c60562065c2ad05b500de06580370c951c3626b870c96370b2c6fb4b17820210e258ac065162318042f982da9613056408d849c9603))))) (q (q (q (ReplayFast.packedGroup 6 0x52469c83e71a790e66694813f1a4904b66928143015e02dc0a885331a4a02ac072802f1ce6112c0968e79155e34b42aa854d062f350469f82478cf22b120a2c2cd1a5904ce69280ab005e00647398e75089614cc1cc8d39026633d418b80e11a5201dc78481a9043204d43358d2c826700bc739842d089639d469280e5028a115c69e81b7026639e40a186fd0a6634940558bbd17762abc69689730aaa03cc6a08d2707ea27f20a2c6fd005e39d42998e73085a39ec0558d3b08ca05141238e79155e34b42a6839d1a7d0e660178e731a4a0eb469e84571a760ebc1cc8cf4875f05240a08d28873300bc73983ad1a7a115c1cc8d3a875b036c0178e750a6639cc216844b1a4a02ac0728bbd177606dc1f38f6300fe00246938d2d01e625ca123cd2501ca112c22b8145025d04de69281b501ca00bc09b8d2d059e091c36185b6826f2eec5de81371a4e03cc07a897302a1091e7928f6f026619743cc41379a4a06d407283af02e6129c51e80e51a4a06d41d781730156020425384051a5a0b3c0e8802f0cea04dc2258f63104a0eb412346758a661e643498fbd0b6f1b1c6944405810202ac69281b500ba058c33a84ed1cf2284c202802f005a19dc6a089eb0a6615347418d3f1a6e17342c485b693d734940da80ab01ca00bc09b844b05963d8a33bc28d0aaa2dda33ac02f005a19d44a48555056227ac09b46759a820fbc51e43af9a4a06d4040805d015619d433b8f2509da2c8c69683af051a00bc0dcc1b91ce50ebe69280e5005e00b45bb85551a820fa469c83171a5239cc1d78cf496ef08ac09b82c708962092591c6751ede0744167820a958b0e7469d431d82e60fac2538ee11a6d0b16770831d09960b1255cc021004e03240634a3d9d0634da51cc195187925ce2a885570c09069e17b825481af35041f9806100fe08c46948d3f034e0cc406b86e30c860c6a45dc6b702550f7e69c80e1071233d218bc021004e038406340ab815609dc6a041b39a7a06cc69b40ab84de00b40558255062d02ae013826f00420f7c0178019177a2eec15980ab0b8a154e2a78552815700bc17b83df04de039421880f5085a34947708d271a6e171429985551a6a02ac34bc4fd1a790f7e1398d2c8503017469241e99a5a073469a8ab90d2e3dbc76f86d507be310c6968d35039a2ae43498e791ede0fcc140813500be34a40ee8d3901b62eb46928f41059a07a21efc3f3050214ec09a805f1a520dac00583df1a7a077469c80db175a1b8a1efcd29035a035c7a0438591ee171c6948bad0a660f9406d8061070a34ac73580c1140e0cc46928d2d05360b3435286a11ede2f921c2c8f70b8e14cc69485191a6e0f9406d806100c60e1445d8d2f1182350429d8d2d046228f21c2c08b07ca036c03080c7070a34b429d8d4102da0a246988d2f065e2e5a1c2c6cb051a34bc6a0808104b225ca0eec1491a6a34a407081dd1a762eb42888415070a34a406b85d31a8209dc1f981c71a56171c070806100c60f7c69686cb1a5e22ee04082591ea10f7e2e98d4104ee071c69580e107bd0e1669f838501c2077469d85110bae10521c2c06301c21e3c06381dd1a7614446948bad029234d414682891a5a34bc27d853904f2112c6278d2483bb052469a8385038e34ac07081491a6a34a406b88f703ba3b141188d2d06620f7c6a08bcd0ba634c420a81ab158a13fc5e1869287bf34a419881cd01ae018c55c86931ede0f0435286c1053634bc62a890309fe34c40d581c883bb05246228d348293052400e833b06860f7c69f867b1cbe07740ae467b868634dc041833b1a6634e41f1867b071634ea33dc8f71a52035c45d8bad0a8e15346a08d2d0b9e017c7f443df82920cec69983df071a34e21efc14906760d0c0ee80e1003a057478441dd88ae144459184f509960f7a0a4c0631cea39cc22b8d3b029234b42a68d3f0f1e0e5c69c80e116ee34fc03180e11d8a19ec36581dc82932fac51c8d391a5209cc73a85331ce6112c69281a9175234c406d8bc113fa34bc0a48d2697d734a47398d250352112c73a853301720b343354ba9859e30545f54a399a5239cc69281a9089639d4299806301c224146a08bcd1a621e3c16780c702620a243378d2f1dbe1e62482cd291a4a06a461348fb87e234d41fa83ed1a8234dc1a18bfa9093077c12a46fd81ae34a2360c27104b218e218dc277063508261048d348d6f04fc69446a7829e34a233cc3f307ea0fbc69a85759a7a302c69b43c3859634c21b3c6d10f9202040058d2f06d614cc51e431b8b9a0a6a18ccd3102b20cbc1658848862f09c469742f3870634d20cac23104fd016602c8d3900c234a40d4813f07ca0364165832d06360f0c3378f25019e0f64342827b05ea0bcc0e481c30a0a065403f8366832b065433c8e470d6e1bf418b831905062ea21e1cd2903520184095800706cf09d4276431b9a52036409f81a91cf20f04098812b0386113c0728901030e34f45ed8d370a3209fe1c08d3e847b0b2c0e6827f04161a4c7b78e791e8207a6003812a80b30b2c694813f0352016469681cd04fe082c3498e790262112c2278a391a79016669480591a663b1411881e901ae09d4165832d03ca04fc0d4825704ca05a411e86a50d421a9c79284f10d820f041ba82f3062e30fc0e141e99a7e0b2c196813f03d228042ba85770bf2) (q (ReplayFast.packedGroup 6 0x840708d2919ea010c6968d25059a16a2021c0c1008500862e980211a76039406b80c7011234bc05d80ab1a59035e69d806300ce33d41c38d34817734ec2e980bb0d66035a05dc0bb04f1035e13986fd01ad039637e826f051e0a241468d311a5e34b4164832b0752035e7b786a5052a096469581c719ea0e4c1c38d331a6a0cec5fd40218ba610542888d3d1a5223ec0d680ab1a5a008405dc5330af902be05d8cf481570a34021c5490b7d008637e82730b6630cc6978b4f19e9006667a80af016e02e4010878f003100860328722803334a467a8019008634b40108d3101ca035c28886f10156170a06bc2c71a520cbc67a8019016e2ef45dd84fb09f2035c2258621094e10a44808d27186219a43378f03019e190c0b981b105ee34bc5ec825702d1039667a813d0631035e27d80e509f100866948cf5008634b400c80d709f613e401080e597ea34dc1f58d3508ae34ec0ad87b90925008627d844b003204f405780111202349c01082f70b5a0ca473c82d105a619343f340d799ea14443788661015715542a48bd51a69010e05780b701720252010c0b709f613e422584a708f616b200cc28d051e34b45e48d30802300bc0798d350022349c00c83f107d6010c69e40198dfa349400c81a91a51006669280191a5a0b3469280ab01ca008407b812c8043035c69e80111a4e00bc0108083008734dc25c8ee0804300646968d2500ba02ac7a08f6f0042350414483a91a5d00860798d35015614ec107401981ae34f400c82851a5e0a346a0808101561bf4692805d051634c40da8663008600840728d29151a040a010c0111a4e03cc69a84a7097217a469b401981fa04dc67a80111a4e03d40798d35005e00640108027005a2ef45dd819504460894099899e826f03cc69a838301f904ce2a2827e81fb035c69e8ab90022349c0798d351a4a0174055802f0042009c69c8d29018e06a40708cf5027a03f4225844d1a76144427a84a7097234dc04183391f66059434f803d00760ec46998d2b078a30e207ec0d71a7a004469380f31a6a349405580e511e2020c1be8d371a6612e472e40d78dfa004469380fd01ae0b1c3748d2f010234940db80f31a6a113c05580e50d6e23c206bc0d71a5a03f469281b701e634d422780111a4e02ac07286fd1ec6020444d8d2e81fb1bf469880f31a6a03946928c2f0cca3c9406b8d2d036e113c02e80ab1ec609ec697828501ef0044693802f005a02040418d2f01ee34da06bcd25036e03cc69a844f0156039437e8d2901ae350407e8103827e23c207ec02d010234bc07e8be281af1bf469281b701e634d422780ab0a76035a07ec0111a4e03cc69a8d2501ca0bdc1808d31059e199408186c681ef09540bd8ee081af1b4c31e836a802303cc69a8d2500ba02ac03f81af01ae34b40d986fd0a6603dc69e844f07e2198c36a801106d503de0d38d31004e0c7401081b302a2350406b8d2d02c605d40798d351a4a00bc00c80f707d60f945d08d371a7233d407e8d290abe16a42e982c713220e6207bc1a71a62009c18e80210dfa34940d7807f02c6017405580e5005e00647d98f03026e0b1c19482f7056605cc07b84a7026504de37e8136834f035c6968d25059e069a0d9cd2501ae34b416681b287330ca41598bfe837333d42d48d288367069c69881511a8200840138c52834f0c7437e80d71a5a00b41cc81b90366069c697439981e634d46928021004e0f940638d3901c233d45e48d28863b1bf40a88d4101ae34b469281af01e634d405580e5005e0a3c1448d311a5e0b3c17c8b23063a06e20a8c0d71a5a34940d780f31a6a02ac29d83f3073a1bf40a882cf073234c21cecab91a4a035c69682cd02a303cc69a83f31a4a06bc055807f01ae34b429d863a81af1bf40b180d702a234941ce8285051634bc69882cb03710e7603f8d25035e02ac02e816301ae05442768e7901e634d4072802d0456089416382b114723d8c33280f71a72112c2268d3d086234ec28884f482a303cc69a802d07e60fc46a08d3d051a08ac15880f7086204ce21684fc81af058c0798d35005a04cc14586fd01ae088c16382b101ee10c4216813707e21a5a09bcd25035e01fc05580e5025b1adc57540d782c61bf469281af00fe03cc69a805d015604dc6a0812d01ae0fcc1178cf509de34ac323814317bd04de09b8133051603cc69a8021004e15240a88d3e826f03cc51c8d3482671bf469881371a7e15246a08c2f01e634d41f981b91a5e04cc0d9cd2500fe01740d941b99a4a01fc02e82f903671b1469441379a62058c0798d350042009c2b2812d051a04dc1f2815187be031a09bc0f302c61594096828d157234940d7807f00ba02ac07284ed1cf230bc45d413385ee2e7a096c175103615642ff80f681e704cc0798c2f1a6103ce692805d025a2eec5de8151037234b40798d27035e02ac03f839d1f663c0c09b82190aae154409982c701ca00bc00c8021004e00b419482f70566305c4b984311d0613f40d9439d826e05440dc8d2d04322ae2079c0f301ea25ca09bc1331a4a04dc0a24399850e34bc37e8bc0826f04b40a88133058e349402e802d0aaa15345c682231a8234fc697828b0b9a1bf469881b5026e284c1868643172506e669282cd026504b60998d2507320f0c0968cf5005e0084013839d018e0a3c0dc439d81c2) (ReplayFast.packedGroup 6 0xa141458d3104de030c032800919ea152c10c8221043a010c69b83cd00970df469940439a820fcc6978081001233d42c4890d06fa34cc0218d2b04ca01d2021c6fd001233d402d8011177a2eec02a88e9040207fc1538257121e0cac1898ed6801f0194108400d873634fa005c25706e500260078d35001a002c69f8009009a34e2007c00f001634fc02580e11a72016473a400f801634fc0218d410096038469c878f00c6004429985551a5a09cc00786a51ede08340e581cd1a560124019805986762e52007c0431a82002c69f85551a5a09cc02580e11a721744007404b80863504006878f1a52018c063826f051a0a241478d2d1a5e34c40e8804b0a6608347b786a51842303a025cd29008635041478d31051234bc0058d3f051a34b4006804b1a7217442fc86a51ede0ea41678d24808700340058d3f008614cc29b85351a5a34d402c8d2b188e03042964059801634fc02185351a6a14dc6968533001a016406081db044901660058d3f001a010c29985350a5a34d2025c0e10a59010e0258d39001634fc0218d35001a01367628c368097035c021c0431a5a34a40258d3d009a34c40d5832f00f634e41f4805880f70034070807b026a077202cc00b1a7e17342d1800d1a72176c3c18781176d01360058d3f0b9a168c006878f1a520a2c5938d390bb62eb414083e90099012e0058d3f0b9a1e3c13b85a3001a34a403183f5035a012c698828b018e03841408d390bb601363c18331176d012e1fa862f0bf216e427486a080872ebc0058d3f04ee1bf42e6800f00be1e3c03180110d4a1a847b786db041a2afc69b81cb1a560d0c0248032801b002c69f878f1a52018c37e80091a72038400680c704de010c6a0804b045a1904696813500be14dc1988baf02920c6c69e86a50c860fd47b786dd0dc5012e0058d3f008635042e6878f00c6002469c80e1018e09bc37e8d291a56012c69686cb043234bc1328331175e020412c82430f163d442d8895a8097002c69f85cd04de1bf46948537039a08343338f6f04b21a9469785f9050e34c2021c00b0f1e018c0048d3901c2031c14682371a521e3c03180091a720384063828f1a6206ac197828d1a5a0a2469781d104de0044320813505920134105863f1a4e1a4c0c38fbd003702ec0be400d801234e469a800b1a7e003409a8251186d003669a8d250dfa34a4198800d1a62006c1168d2b00b2051c69d401b9a620b2c69481a9001634fc69682d50a721e9c5fc83651751003669481a9001234e407086fd001634fc0318711001a34b411b82730a720b341b188f50c75003603180e1176100260058d3f1a52002469683311a4a06a409f800d001634fc2e886fd1a52006c0e486850d123c943218b930bf20a7418d8d2f1a62095c6a081d906de0dc461a8d26803734a428281491a7900260048d24801f1bf445c4009801634fc004800d870234d2004cd29035209cc02f800b1a7e174437e8009001a34ec7f483e307ce15d2006c00b072e34fa004c0831a6e01fc69380811a5e02cc69481a904e61bf40f687bd089614cc004800d058e1ba4698400b9a52349402e81a9003634e406d800b046208cc6968d2b027e23dc19882cd183e1a4c7b78edf1cf20f04352812b01ea0a6c00383fb0dc5002e00d8d3901b634a469281a900ba23dc0218d41001634d42a38bfb0f7a007433d8d371d9a34f44fb85050d021172005cd291a4a04fc00d8d391a52146469b8d250022002c225844f1a7a003c03f8d2717b612e435f84f4801f002c00d8d3901b60f94692805d1a5206a447b84ef0d02113c69e844b06ee34cc54a845d09fe13ea005cd291a4a006c69c80db11ee0f940d486d1001619fc3e48377001e0b1c699836b108e14cc06082290289002e47b8d25003634e41f28d290352036c36880431a8202040058d2f06d60a2429983850b7d010e021801b01ae34e2021c01b1a7234a469281a9027e0cc40a48d3d0a0a03d434486431179006e2b280211a82349469480e1027e077469e83f5038e34ac0d4805d00c61bf447b801b008608c469682cd183e08f47b78d310e223d02021c565004235046928d2901c204fc03b801d1ce63124021401b91ee1bf42b280211a823494694813f03ba34f41fa81a91a6a0394227801b00961b44699886f066a34b41b582310a660d9c163822681eb1bf422a40e58aca00846a081c71a5603847848077046207a206bcd35107e34a413b83e500c2036c0ca80d70c8634940d483310ef61b8a06bcd29066222f205dc2f70d8d02ae69780d71a62039406b8d31065e053c5d682c70dfa01a400880ab0436085c0ac885110ba0be4693817d030e070c342868909e2190c05d82f481af09c4040814f175a0b1c37e806900220a2c16982d101ae34940ac8637066203d43f3875904361d9207ac2c70c8e193478a83c10262072422584ff09c613ec69e40f3843603cc198814f00d2056442e40f38426085c10d8331029e0b1c37e80d71a6209d4072824d04ae18e45e386a51a5613c450382f50ae234fa072c14f175a0b1c37e82f70d8e033c7978d2481af0cc40a78bad058e1bf4034801105a60b4469281591e5e190c1ec82f5017634bc0c487e70c8e193478a83c106ea03445f08d26817714cc19886fd17261b042b68d2b140e34fa055c33100d205644144043920a34b2010cd3f0ba6))) (q (q (ReplayFast.packedGroup 6 0x2b3a0b2c4d5060d055624b8c0082a70194365415189921c620a6c42117e505260158956821b135c08641478c1227ba0a2c627058104f6306887481a7034c24441378aee1f92099c4d10a35003e076819b001d048e2fa8c248207040c0de81c11191040e38a885e81fb046c00440f593ce0bfc4f380f513a603f44e3847913d2139409b40fd93d2048c09989e513ce03d44e989a501fa04f453581370e6a1cf42708585098227342148103061e265400a8725052608fc45484cb02c614344d683cb0325040e07a89d3134a279c09e812301fa04dc27089cd05ce263c535873d098204cc4f28ec90b46039428683f70bb6040c2bd8a70827b279c07e89a501ea274c24284911372210c3938566826f279c09180f513a63e4453541338b8e3102096c4e50c9104ae4078a728207132c0eb40fd89ba27a430680f513a603f423b80f513a627a408186350e9a1304285812386622692081c9a513d20c2c196830f0492265408187090e6e279c07286bd1d662782081c0f50a16274a07ec0f513a6279c24689c7134a27a4173898f01fa0bfc3a240fd86160c3c39682ad132903de24d870c81eb31040eb86ff01ea101c0eb40f58bb2279c26e85a301ea11b44f48c050aca177207ac5a313ce13742ee856501ea27a44dc8487180903d6267851a81e714742b5853c819f033c0d1824481cb1c7425788fe81c7038c5c385af1715038e2d385ab1705036e5c48b910b4a2e3a06ccb63022e3aaa06bc8cb118d034e23e886c81a3135413140cf851608aa05fc167173902ee151872a816f27fc34840b39d561a4408b807881630c3c7c440af9d621d2435c86f702f20bea055c3471ce5020e07886fa8103133c08d83050c0610942138987058501ee1d389f9048901d6076817e8033187410d82db0c0617f42f7860108ce0db44cf806f003208d2035c4b10b41016e4aa8a4480b3138451484ac809b1ab45b7403d8ade00f42bb857116e100f62b7803d16f9012e2f385f10c5900f62b7863280770124766403583ee09b2010c35917d9006e290836d0ab10066028804902bd00461528c1a801b00bc00e81228017054c0aa4009892e1cc2003c6010be60b5a002c14d109e0c4418a8850800703643454001801233d4000800d01c609dc0018d411a6a0e240104003800209d469882711a5e09dc6a082731a5a02d4692800d019202f40048cf500222ef45dd855506de0b4416989450286112c3f38c510c8d00060008009001a038c0038d371a52006c69a8d2519ea001469680030c8e3c5434681ed0f7a112c2998c4b0b59001e692800907de0fb400c40039a5200146968d25001233d409e800d0002006c69a80c900d6001c0018d331cce19b4299844b155e39e42d64005801233d401a8001003634d400680c1000a34ac0e98a8912920c5a002cd25001233d409e8035001a03240608bdf0c8e193c5e58643001634bc61080051a61002e3278643006a000400d8d35001a03240d1836f0a9a350469f85cd00160a5a01ac001058e00d46968d25001206e201ac2c7003634d405b8d25001a03240048cf5006a34ac694813d17be012c79780ab0c8e24043218f150262112c19b8d3f007621546a0403b9a5217342fc889b1a6100d601a8d29001233d407980aa806b0034060801b1a6a2a2469f81d3001233d41128555048e350200dcd2500120f941f983f11a7200666a080191a790006692800919ea050c5d78000800b073c1a0400180020014696801b1a4a0034064800919ea016c7698035000600f401d8aeb1a6634ac1638074803700445de8bbb0102020c03f8d2f1a6e349c1808ebf096a18b2002c00919ea34940a1800100362ebc692800d0192002467a805b1e823b4c0698f6f000a112c10683690a66082200dcd25001a03240048cf5010201fc0588d2f1a4e19547744001801a03240048cf500b6349469881b500023d0479284ef0d02006c69682cf0099006e00d8d251a6206d40048cf500b60034064800109de191c0038d3300b200d401d8d2b00eb074c00680c1017e02f40048cf50022088c019833b045e313469a40599a4a34c40da800919ea016c00680c900023cd2003c00919ea00f402c40019a6234940048cf50002001c02c86471e2a050c3584059801a03240048cf50d4e01aa00dc01b1a61012e0958ee717bd006e025807f1a4e001c1638d25036a002467a80111a5204f4197812b1f5619bc0c380cf0035013669281b5001a03240048cf500b6004469482dd065e1b146938bd301a1012e69281b5001233d41638636808711e42428aa2801b2ebc0068d2d001202ba007c4b302fd00360048cf5001e34e4179800f1a72002467a800d16520e3c699400d801e34e4004800d19e9003e00782851a5e0a346a086fd001233d40218d3f0b9a012c69582430b12013469b404b8086012c69f404d879a0e54699404b83a6002467a800f0186019400883951a660154019833b071234d2021c00f050a34bc040828b1a620a346a0826f001233d40218d350a9a1ef469b83ef0b12012c1178c2d058e34940da8636809734bc37e8d2b065605aa021c04b00860f3469b4043801e0a2c69882851a5e0a346a086fd0b12010c11780588087003c1428d2f051a35042c4804b00860a2c69886fd009a01665da832f1a5101360e9805515f230b2025c009009633d2021c00f051a) (ReplayFast.packedGroup 6 0x377a020c533026a0b1c0648041089a050433886d500ba0fcc5d587c880bb0de470b404186f236ca001c0630092074c1168c29044601dc05e805508da0304623803b04920a2c32c861f0a8a01e407080031bce010427f85031c4a13d43df8872808308b4024807701c2000c7148de7198a018c0608c47007602f40e98223049201546db8c2908da0a2c2a28135058e032402083f507de389470f80b51c0a13f419784b9173603ac6e6404180c6012411680770182311c01d80bd03a6088c124805501c2000c6db8de7035219646af807d00ba00fc2a2861f026a0b1c0648c290f9213bc575807f0d02039c6e681c51772362c0c3824305a20aca001c063009208b403b80c1188e00ec05e81d30446092402a86590c3e151403c80030716356a001c063009208b403b80c1188e00ec05e81d30446092402a86590c3e151403c8003071636c2001c055009208b432c81d3044600ec03b80c1188e187c03180bd0492151403c800307163772001c05d00fa01542368049045a19640e98223007601dc0608c470c3e018c05e82490a8a01e401f8135058e03840648c290352141c06f80610586383c1448d8d008203bc1988295177203ac34186811b9e194c27780030122091c13f8e3080c308b40248077019200fc02a85070352017403e83e909de1a041988bb880ab00fc116804900ee00ec07080c90cb2015402e8061011204c40ab8d611bd238bc03e81a906620a341f480b90d5104c6024822d03a62be411140df835201f407380df15d60fa4160408980c20154116804900ee00ec0e98223058e038432c8d5f1c46379c0ab8d8b01721b32030c22d009201dc0608c4700c600ec05e81d304460924614865901920384163861f0a8a00fc03c805500c22be402e813502ae337471b8def1aca08a407783f3066206a403e84ef00fe1f243408dd1089e070c719818717b609041a640799852074c03c820104a20222030c37707ca015401f822d009201dc0608c4700c600ec05e81d3044609242a2861f026a0b1c0648c2904022be41528eaf02ae0acc6f08dcb035201fa02ac063009208b403b80c1188e00ec05e81d30446092401f8055031e0184116804900ee0304623854503a6088c30f80e1019202f401d8659185230ac6a28dc51b7a367c03e83f30b9e0574114833102620b4419f83771b6904c61408dad03fa06ac12b86a880ab015405cc25702d1015601f822d009201dc07080c9007619646dc8dbb1b3a350c6db81570b9e35cc36483310532195a01fc22d009200ec0e98223058e196401f816904ae015405c82771ac638bc6f686cd02ae363202ac03f045a012403b80c1188e074c11180e1185209c47d8861f00aa09dc714838b1c1d02e613b8dba816b074c024822d044601dc0608c470c3e00ec61482d10596057201fc16900c6012411680770182311c01d80bd03a6088c1248533059e3ec401f827704ea02d411686590076012403b80e103a6088c16382570172030462385450c3e02f4614806315f2055c0778e0905a223a41bb8e1c817338dc6f88d6702ae1b346c940b5817202d409a82c7089a04c433886d506d60ccc06c8200807f09dc01f418f82ae2be201fc22d0076095c05a8659007e3714116804900ee03841bf8dbe807f04d40ab8da11a8e35d401f818f06621942167c22d181909c613882771bf901fe03f88268597022c302834904510b0e160837f1c3a0f246b642c19c1e0f246b142b3810e09ec03a429d8d6a09a214dc16712c50a5e2f28324852b0cc45d1428b8c42119c5d985fb0c060a2a146c5cf1c450a2e37c89c085132bbc1bf8ce0850b242448982e712650a0630f82a505b109fe0c38bda84f7189c3028279886210bc019426f921624f4173891684b30124100425586922312128cfb104d1093623984851259092630f81d30ab2080429080d8848f0f941f483e31c41090e1978dab089a38120dbc1b710c20bbc4d341b785da06da11fc40d0bb108f656e8583172108ae0fa825283bb11cc4004139827207744614015802a0542111c0770182088a114c063008e301a113c42908c90006000825b1b09038e3a1825304ba07d40fd86591d9a1abc75f84cd146d02261528eab0c0a10ec339405580aa074c100806501122e341528eab11d2043c33940db81c6036a112c5f70c02156a10ec59d0b36259a10cc57b0bad077e0ef8734815f1384057417782ee0c92108ca470ee9083e2bb8916841b059c20c8f81173902be0b380ae84173a141dd84668273077409c41ff83de07dc01941dd83ba07fc466420981860c920ffc315115d07a621087d483bf1a3c74f41dd861e0c3445b41db8b2a26ba0ecc88d0b1e315a07fc0ff1355075e539880f0e4107465b38b6b0e422dba0e7c9d1114e06fc4d041cd880e17720e5c2ed153d06be2ca858d035d04ae0958618839328d42c78a3e838f2b2c2c78ad683830bc456341bd90ce165443441b9931212ea081c1031586236c0dd8886836f0bc442241b5959622b44ed41a7834e06ce1b084be8363214c43141af95920f4c07a41a7959a224c17589dc833717dc2f785fd0c0621220cac6010bee17f430181df173e2f8c2ad417d82fa0afa0c9c41f09ce11420c4c6ad16b905ee0848119006505e623884bc828305045cc41758c2e1f6a0b9c3b90db105ae268804a8037187400d41698092)) (q (ReplayFast.packedGroup 6 0x1cfc00880d9842e0c92057c0d90aee006c0578a7d03823a8411440d98aee006c0578a7d055a18a45ba860d16be2b1c09b878f16262e141e789d704061d0c0fc81f101f21b945a381a903823abc06c88dd04862cba06cc6210c123abc06c873f11ba0d1c18581bf12b21d02057c57700362b1c178888f015e071411440af8aee006c5638b7516be0bc4447830f0c1a04dc5898b85079e275c38f8eaf12f223740df80af10b2225c5a384dd165e29c4265828b8b3e2ba2144c2ed07490a0617689c484ff0cb4285427785da278a13ac1bf10b1090e0df889e826f006c09b417d884613240be80ed057d0896064860483d3181c31384230c0904764908479124503ae125826681730c7c06340ab803a047200dc27f054a006c3f981e88037089400d84fb0156006c112827704fe0a9414086090c3e02e40f482750aa6087c24e82430f1e036419f842f01d638ac1bd8e1884eb1e3c2b288d70a4609d2140c0ab0036089413b827f050207a213bc62709ee09da140c2a50c12187c2b28281043e0a2429083470ab10a263c780d885030a94304861f0f1e15942ae855b068e148c06c4277893a090c31380eb19c9097e090825e84eb148406c422580921e3c2b28275044a098e2dd80c6844b012400d861f0aca0a041108276841f1354107830504c60d5c0bd420f89aa1094064817b06b20a420a2c5230bfe14840bd830481d708942bb8461126d006e075820f04fe1824152801b183613e42a7814483d302ac0f4420f81561e3c13f801b0022087c2aa87410856083a00dc565003609fc055878f0512087c107c0d903d307a41074289802209fe055820f05da15dc47e42258aee24fa0f4c2f10aee20c2075c0eb04fe0122075c0490aca03ac1108224829b05340f44225844a306a13fc5bb04ef1e3c2b280c704eb10342ee40eb8f1e159407585d4848715dc24389248157012412180aa83d30d740f442438436159460d82d50f4208942dd8324815702ac13f821b0c3e159412140ab8092159405582770aca1e3c13a80e68157086c30f8ec7044a156c2ae85eb01550a062ad855d0a4239ca13fc577036509ee3b88ac884870a9412182d71d961c0a13cc071018d09de10d861f0f1e159416b82250b76031c13ac0710ea909c675e86de84bf043c019425985620b6a128c2f1122d0906152824084932db44e142478e9e229a121c2ad0483187c726422d8d76277a024c049007a086c30f822d0c020b6a116c049007a086c30f85650ab617045a241c18382223a06fc2a51d56037c5784229958e0bb44eb4227854e2bc40fc85cb0e8603b40924223819201fa040c49b0101080631384c70d3507fe24a81e8816b106405a41fd89e6089a0fdc407026502662c7809883a710840c741c582363aaa0e1cb5504ba07ec0f9860302ca05220ddcd230286370a07bc4d701ee045424d8515096e067a012c02510ad06ae012827a8353009413c41a1804a07fa0bdc02502f5036601280d8810300940404083804a020a0c9c0250f3d063e01287a48033009400c416d804a2d2a0b4c02511d10576012899e829300945b14105804a04120a3c025145d050601289bc826300943854123804a26da08fc025130d0436012810c823b00940a440ef804a240a075c0250de1039e012816c81bf009423440c7804a031a019c025006503260128e428177184420b82a30176149c2958a5a8177184420b86250e6a1a3c05d85291d15031608988b08173182415280aa816b02ec2948be881330bb407a4091820e022601284c480ff0d5c0684077804a04744df406789a21a6a032c4c90f11018e051826c80c3047c508825e804b018c181802505ce019c3d5835500c21ea2031c30300ce009417381a1017211b405a87770f56018c03087a90c9603e421c84490b3a165439e87870f663acc54b857b0f5d01861818067016a02e40d0849b092e01da012c30300ce02d405c81a1018a1ed43c2806106421f0c186808900fe0df40328063004a197c0ac406580ca02446d34061854e2a4c0304067817206841818c3b00ce01940318123162a051c58088e50e8603243f8881106d202642508767023e1dcc0dd8d0d0286367204cc30303422d4c05c88e50192207c580881100ca048c61d8b15028e1fc41b4874301f2182c16a830b08da182475080770fd202643708e470dda18d40c9851309ba1fd4263851681931d0c07c820300ca2c040918c3b162a051c23682f101be3a8406488130fda1f8c3fd8a4a81933acc39a870f0d1e03243bf819d0ef903262b881e50e3e03243f5819d0fc1032628e85310b3a0d543c640b983420c0c61d80650172048c58a81471602227406482f101bf1d5c38f875b0b3a1d8a064c06700c61d9c3f8881108fe0da468f81431b7102e6181806302c202d605a82e705e21d7a05ac7b505ca1d9a04cc417127102260338065011102461668df481132c6c6d4407f80ca018c68a82cd19fd01e609f8d0a80ef018c584816080c30264405405d92fa167c5764055973e099a024c9430aee306449d40038092074c1168c2900ee088c01d80c1188e000c30f80bd00c60964152828101b23bec1a34003809208b403b80e10d46000a020c37b184500fe70d8e2d06ee38d2001c1d3009208b411180770182311c30f803b01c202f432c80630492151401f807900aa000c1bf804106f2) (ReplayFast.packedGroup 6 0x35ac71a8dfb1be606b41f3807d04e6017c0664113852e282a029c05306bd03360668ef281fb03f416682c91b5903f64518df881d723b45908a91041a2d5a071c17100cd03761f083be803b00bc00e8124818b04a412940bb8b36224205ac143016a1ff203cc0790ff902d61c7837d1b6d024e049848f08ee21fa049c88b08fe2cb201dcf790076094a035c4130dc10186310849903f9010e5428a690fa229f2016c60f0c222ad2010c02d004201ac0218045042a243405482ee808700841778021005a28b410a8a03008a22d40df806100d6010c50c84850f6209d4486822b038e29dc549811714760a7c0a0860f14f6254c0b98733076e10645134043945a09d406e80bb1446184402186f480c300b40108a8e808b0084022821500d603141774045805a008410a80b500c201ac0498044816b00b40108a0d00c2290c10a8275144602bc50c847314d61cd434788ea812730744864061804200b45168061012628340168021042a3a8c50c848504ea28cc1aa8a4314d61cd4387868f0b3a0ae44a785e100c607942984093804200b4540406b805a0bf2030c02d0042288c3088275145a11e4312873d00c228640bc8a4280c300b40108a23145a085408a8061141a22c4175894e80c3184413a84790c4a1cf426084ab00871394521402d80c2008410a806b005a010c0e4406b816a01ac01082750126163c50f826f142e0bec0e3862514620c1c39a40bb81ba2872030c02105de0084030858f1455018610a8021005a02d4035858f14021eb413780610456307453b8a930e6a03e408b88b313ea16140c8814102e62892035c0b50042085403582ee816b163c10340938c220a140e382b280c3008413a826f00c2071c53d8a3080c31ffc50b402d8042163c2c88a0a80430b9c13d82e7004200b4049806101c60852049c2e7004200b40498613042a09d45648ac301d6294c07e8aa9090a02ec3128ab70e6a1ccc35c8e47016a2af4265842915b60c547c281630e5218d205ac68f016903f63e9811b038503ae010802d14ee2462049c2e70125038e0548918817f165456b40938042111a030c2e7004208540168c1d123100b617e802185ce09ec10a8021017e00b40498043893207ea016c215004202fc021806101ba184c10a827517ee220c312858f0e6a1f34137868f045629dc07c81171d3e00b40b98aba81bb135407e4061983a0182068c49708420342022c49902261afc022815a817f0b9c1e8402185ce0082054c2f901b90226243847d136500862c7804301522a9c5598089004202fa06ec609045629dc0fa8a931c9e045c053c26d0336029a05fc4730c2609d431287350d72231c1008abb07a201240d880bf149d02a6021808905fe0852044c613008602a413a806104f638f431287350d1e08ac07c858f011102a6021821504f601ae08d822b00c3163c137404f806206840754021842a00842698043022609744b881a5033e013c2fe82ab02b2037407185610151010e2c782c28043184c10a82750042010c03586250e6a1a3c03082ce80d708540358915022608ac13d42cf8b1e0b3c3b8406181f2044c17189991142266a010ce3d158209d430986250e6a1cec22186f7042a045403081650b1e1f34161802104b901861718215022a0c341a7806500c226740dc83ab13350c3613a858f15660b0c1378a9b038e38ec56342cf858608ac13742bf86d215020a3cba7028e26120cdc0c10336099a10ac215109a08542c782be842b08542c782ce860f105c28f872b053e2a4c17741a384ce09b40d189fa8043180c0104091854e02420cac5ef03290c162038e6e82cb10940b2416d8c4205b2165c2a5132d07260e485950b1a28ca120cac31552228455b41c784821c7c16581c70b2a163438d41c7838e0b9c0e442cb8af60b2a181c1f50456018c09480a104d90c060b7826c85f317f4549424184820be214bc3551411030e061829685ff046c5088a7885ef097c08f825285d30db417b40218552097c0108140842b0b9c174885e805b050401641e3842a078a044cab3033a2a9a016c149005a0222048c0910e85092e0fc89f283c7092c0f141dd83ba2c1c245887c85f7285c2398a1e813b3a7c0ce8b2a806b027401a42b38c1e0aca17cc27b05ce0bba17bc60308cd0bce0a0807704b90bbe177894d0b1e253a177c59305d716745194245864e0a9c10186f3048909ee4ae827a85bb304c0fa8b3a856718443098a2084eb15c42bb82b3003628c41738274858305f43dc41d38c0e074a159c2c105650b4e0a0825f04b90ace00d857705a60aca16cc47d090e2c0a167c2e705d2216a160c5770036159416082cf05850b0600d85650582280417682cb13190b4e173827a85a317f434342cf84de0b2e30481f514ee304c0ca8af085870b8c3a942c18036242a15fca0105e2212a159c94d0b2628ca158c1930ab50a8e0808aaa809f013c02881a4849b10b4146411d849a047214cc409053100de0058879006d0a6641e82f1133100de6b48d211b8200dc6e942958c3e16ec110855a8087010c558847315490a462c880f4851b1884537428b837e264a09bc4e514e5031e20580c681ef217417789a2815f133c3038a8701ed01263148066803715c400d857704ea012405781370aca0bb44eb871f12f2073414542758ae22b1a121c30f04e902be2b880ae8383)))) (q (q (ReplayFast.packedGroup 6 0x88c12f407d80420714021c76b0e02010c23681fb10e5010e3b5870100420a9402184070bba05dc0c48af0808f011c05240438042006c13d87c100fa1cd439d87330d1e11147238091027a024c2c9804312ea2604058896c81272dec5988b61016229fa048c58f0b3a2efc4b7407d8c4a29ec3088b370b1e2cba03ccebd007101b60e282b4806f13dc01b40678b2a0772029c0fb058101362b48b78808f230411f40458ad20f5a00ec52303c5002e21f800a801f0cf4738400b803a014a002cbef095200141ee84fb06ae10ec3e782c4800b2fbc25483e08003002c000804503ea0012005c00100162bc430482d08017000400582a71526008a005c00b001e2a4c609819505b9003e02380008017003c000800b008f0114002403f8b1e2e0a005c57b0015003e000876f0ed607d4031400b83ea30740d1400592d6002a000c005007e012400282a70c5218242f280010122003c1a38345008e00fc017817f009a132c22f829280bf2204446405b80e20582007c03f001e13442c58004801f011c01f80050bca0004048800f009b00bc153817f099610bc018c4fb0525003e00285e50c1200041258743012200c4041802f054e18a40c78047007e03e47508a77001e17cc52b834f00b62fbc0ab846302fe137401081d90042013421c86e10d1e391c38381d10a120fdc5eb405b8002058402380050bca0004048824b007e003c3a18031010600bc1538459180605fa023c03f000a17940008091005e0a9c1dc817e801f17943a1803101060a9c314860908d61f14007862c808311c458c403f800200fc00285e5012200bc15386090c5218b4263817e807f00040028ea1008e29dc12580ad0bca024401882a70c5204d4304806d019e01e401f87bd068e188c22d845f047201041ad805b0cfa121c1e3805f043a15c4574405f9c36017c1738112807f01e40028001008e3a841ad874300fa055c02085db007e22fc442887b0722019c188865b1c0501060008071082100fe020803e80fb01e400285e50002024401882a7008e01b40d64079800a17940008091054e011c0368ea10e86080c314824b0c1208cc03c83470c46116c0b0405b80b6166c2ce895e80f30584018835b093a020c314862d09b61f1425a84b3178a295a036ca77048a03042088a668083010470983811c19019e1c583791c4d011e0238004809b2c3c46a8aad164a04ac50d4005809a0014054800080bb16542cd8afa809b0014115800103ea2d5454982a90bee180c191824b00ce0174609806d00422e7c026823502ae23ba036c02110d5013624e887309ee01347034067800200140fa8a930496029a002c76b000a0c8c30487011c9e101c313803900421b3c4358bef0301016e4b4859f15c1002e0108976800b016c0fc81f1000a0004010886b001603ac02ec0e902e6009c0a4405b95e20aa40008253022e041c002802110d6002c07480ea8017008433e40058646000408d8b5504ba07c4155802110d6084417b81650cf9000600580b500da0174062823301c21e4c0b780dd0002001402d86091c9e0d6c010886b00cd016e153805b0e85019e0c881a5071a369c09f8dd480bb002c05a80e102de1824000879301ba1fba023c2a715260172005c00b054e1d0c10181f9008e016e09280ed0f89011e0058001099e162a005c00b152617f403c800100ce011c1918115037a165c05d4047836216542cd8a0f15fa0c5452f400b864600844358115027100160108b0a80031e3c00081f5000a0c0403c83030edd00160008a9303ea180c153830100f20aa4115825f000a01fc02d860300fe103c03e80470015016e07d817c808f17dc1744005800208ac21e8163152500060028227000a0c8c049804704a609742fe805b02de124c000814a808f0c8c010805b008e04a40018493102a03f4502405b8042124c09c832300b634740a78dd880b725540cf805a81271294002c14306460014064825304ba03340fc86030bfa17dc0a0833b00fe119c0a580ad01260002064c121021e00140c181f1023e03240ad4183800a048457886030282056e03f8700800b056c0f881f905a600140b287008297008409cc8390b262252002c15b03e207e4169802f0ed610fc21e813917de02b405280e908160f6c7418004827310f4304814b095218b41918181030606640c2818b0271052e21e843f029506466d5813f1bad052e1f0870082870a9c3a1810f14ba05fa08ac115029e04fc67f41159b32050c684407983ea068c2bd8a96800b0c8c0c880790009000612e85f70c061d0c304814b016a000c060881501fa2f64000894a8017024c251800b00fe04520d6c0cf047105fe0bf87c4834b36bc09f8dda833f0b9456f413b96d6139459e40e982e6132c07480328003000409d8d4504b636920c4c22f05a9017602e85990b2e16544b0405d80ba166c2ce8964809b1ab4026818909be2d0205ac6411e12011c1294079816a01e20a6c49503fe0cec0a640dd8c56189c01c8bfd01b9066e2bd875481d71e6c5c78a41181203aa0c8c19b03220df41c78e048337380468b83831bfd01d603a824e832334641bb8d1a822b13dc08a88791c65045608a888907fe21920b1c5fd0d35056e57882530bfa18243b4407997a201e409f8bcf1a0504561fe840110d1024e15a8092819b284413e407d8afa08ea02fce39114a) (q (ReplayFast.packedGroup 6 0x7bc01a8057020a031c017814680af0c9439680558bfa17bc72c404989aa078200fc06f00ad003603c8049011e187c02a801f054a003416d85491f2602aa024c01f0092126404786910022000c0b04049803e023c1008eab023603e4006801b008f21dc023860d005b163c322802c808f027432286110b1e2cfa016c0b1124d007e02486210176023c1528af11d56003402380790926129401d859b005a007c07d84d914aa01da023c2a51692043c2bf803b018a011c53a80c30a8a001a062c1990b1e040a024c0bb001a023c3c88049093e11d41528af11d5601e430f802d0076007c03b80ab8b3603ea024c08f054a2bc4755805103e60b4c5a480bb0c12003402480790156128c01d801e8177023c1528af103e63aac02886090176038439680110442030c06f808305be0c9205dc791011e3aac083811b1d5e0a9457881f300a203e4304800d003601e430f8193035602d605a860d0c2224d205ac11d0c4a163c39a873d0d1e130404e80b1048202ec58240b19d3e0674495409d813a24a2047c00d00fb163c0724079801a15fa02ac00d0b0100b615286090c3e0b2c3ca80f10a8a000c00f8604801b00b402a808f0af601f4000801b018a1474307812909a2101c7c985a3001a09b428d816f08da08d4312820511cd003600080c50c1e147400d81e5001a0a64243835518221892006c1f703de000400684950d2a043403c407d8af6000424c80e900b60264060809700fa099c0128f928133126405e81610462306a04bc00103ee08bc1198c1b016202f4093408f8afa01540168001022a006610d849905aa2934104801880ab000404480010132234404b802d0036023c2bd8791019a08c410b80b500aa0ab439680c706161d44764405580aa033205ac8d10036201c1aa80b514f61cd4347843901f20562066c02d012e026452680cd023e099a066cc1b0bde17f472c8621000208bc11982590259023e000809911a2025c00d857d04361e542fe829f0bde396431684cb019a1654297808f08921cf4068408f811e0bb415d8439155503362ca80cd0e6a0346535823c819b1aac347808f05da0af415180d68133025c01680990002022204cc4d501a205540f0835706b2153460d857b1156048a04bc111025602642bd80fd019a09b4133809701de054c16a40cd8002234400d86250e6a1a3c38781e50b36033429885e10a3a10d457140fd8c1a183c07e40cd819a0d542f64111825600b40008ea3022104ae0168621000201f4117823302220964095812d95ee0562095c497149a1c9c02984f882530004088411f84c20b52066c35506a62a62065c5fd1d7a207205ec5fd0bde1a1a02ac22f00a900b6000802d0113163c066402d805a15ec05f404f82d6032c268840702ee0b5c2fe869c805b0004027801b005a022431287350d1e163c07a80bd05da2efc554404f8002013c2bd80a4819f0a3c2b140bf8002029605282ed188102962c780be81330004067404f8afa02640278407093604ca027c0a5009d045e1098231149205cc08f40a5800200b400d80a50c4a1cec22282ed025208142c7811680af028408c835900ad04a600080a5005a006c31287330b1e391c1768adb0a0202f47c4830b05a904860f7811f82f6056208bc0bd15a2147415f40998002026208ac595036d04462cd883a819f16542cd81cb019d027e088809e81fb166c57a408f939e26ec1aa808e80fb01f407e81150002247208ac07d01fa03fa085ca4b124903f607e807d021503f607e82ed0521044e1098c1a82170004348826e81fb01f42c88ac880fb01f404c40fb92220bc441540998132166c2c78a9c81ef077c53540ed91320bc4411407d8d2201f2075c14d02a901f6075859b00fa2442075c0010b3606e203ac58f00e9013e000858f01e900760f7801c8077000401d40298052013a074c02f0499038600089fe80ff109403f40dd8c2e04b2067c59b03b5033607a82ed0ec203d2064c21705a9031614480f6814b38f417680a48183133c0f0800c817b2da407a40bb961a04dc469402d8c22183c140802c816b09dc56a40b18932057a056ca4d093208c40af400d9006108424a800d051902a67338b5a814f2e7c50a82d6814b12342f14089906e0bb40444093800220d448d408f890e2fa203bc10b054a18240f9807702d209544a34087800202da039c07304d1021624b87388103348c0478d6a80fb0b9c48340758b36247a036c58f12810126024849108f220b2024c92d090220ba023c12103a5010e3bc8804800b06a41dc84fb11e50006000871f000a260a01bc58f164100c62cd8afe804727c45c0401796722c742378b66801715ac5b34005800a1c7c0104005838e1dac3048021054a001431485e504061d0c2e581f103f203b4019800b0c420d2c3ae8169063e005c03a87010996031c1ed40178c421d7418f82a50406008c09882db045e26d2005c021054a001410181f10e86172c07685e503f200cc3048701009209ac03a84cb077206a40184005800a070401040058ed61c040108043000a11b40fd806c800b1dac380802100862d2426a8005080e0634040851b002e048400580470609005e010876b080e0734397822f0bb227e416a40058e02008402182c700fa128c0028087002e021405e8a491e1200da002c4d516923aac0028091042607c411a40918242) (ReplayFast.packedGroup 6 0x2cd40d38b7300062d9427281351012203423b800d163215cc0018acd16ca012c4718a730e0a391c3908b788073003c58c403785b2010201ac22916e500c600181af036900a61248b34804f25445b24005800a260a011c00306161af4011401f95760bb44e54017848e29ac39e84c1003a073c00b401d85da040407b8aba802f1eec4e54005800a09ea007c97b154d003624184e502f200345a8874d0dde161c20183f902ea3e2434787090b6a2284285810110e1002605780a3080e027c007830480070024001806c8013002400080030b1e172407a400980061edc004400b855a01ec2eb40098006002c0048017003e0ab4022807b1f25002600f800b002e00240018037003a15942ee81cd0bae10342d180270c4212640308056804f15ac013401d803e005c033800b001200740398007893203a40038f93039a2f8c04b8266803b000c004800b002e007c01b8001003a3e4c2d1804f040a0d542c780270a3a00a42ef853f0e2e1c3c3478531177e0adc4e44029967a11c401d402795a62ce45c48a8b061e15e43a58bbe803b0d54018859b0f2e2b9457989b114c2105c238851d0541005e01c801e802715ec0e6400b8006163c5b5858f000203d401e8003003e002c00b806700120d5428e856b0b1e120c5c786150b3600d409a82c7003a00bc0098b1711d9004e3738449088214c401481eb03ce009c20d841d0fae1f6400982f4804f079415d806304da10e404686eb0986065c476401d804e1d24383844b026a000c163835b0fbe2a843ee801d0a621c4c2248be9162e2b9c46784cd14e2137413f8634803b00741988d9a807b000c00f803f006b086c2bd87a105aa2c4414a83248057086c2bd816d03ee08da005c00b06aa005e0048003006d002e0018009003e00dc43980390002005c28e802b13aa002c5968b6f004e105c2bc83690dae1bbc38b8bf107420e7c22980f30a8213ac06a85b5012900ae0018009003e00dc4398039002e00042c78b3d0ad6147420b85791d1600d43738449005627b200bc87316ce2b4c59c8b8902f23a2c3a6868f0e0e005a01cc61f043615ec3aa825900de01c41318038802f2ce400b8033171100ee20b861a806b120c30a836909ca2fc2019c4e504fe3e22015c441005314c415b83bc803b07ac0f382b714b6106c20e83b3025d0036241841709ca3ab2004c009001a01ca00ac0eb015e126c26780710a2a0b5427e80b900a5002600f8009003a01cc02484d500aa181c0008003002a2a1c01e4015800201e427d8014803b002410d8077003a007c2bd8a59005500760338009023204240c9801d0436187c02a805d0af600d4470829d0471007630f86070c520ab400e8224803f000c021400980ce01cc26a8165001201945f68841084e02840d08033003e011a004c07309aa181c5438008803f00a40194009800600240398067003e01d402a8001007600f62c780f50a022e3c4768b3d15b22d5c01e8a90807705941ac812300ce015400080030f7211b402880350a4a07a4305858f007603d42808b8f11da2b641218a9080a3045c02882330241014616a832509f60a1c0a883d504c900f60df8477083e059c02c401f8c3e086c2bd8259046e1d540d0807102ca2762004c0670006017426a81650012007c2de803d0afa036c6798698803f1354303861f043609640d08a87003e01440c980cb02b90176001805c80f31f3c27d8b1e80ef001c0aa836d02f501d6210849701520212028c42500a10156039804b89ae181c316804b00aa39f2039c0030ae5019e001896a80a3180c2ff85f5043620740678324808f084c5a1826111b100ee09d8b8e8073187c10d857b056100b600080b2804f1c3c3478435087217845d24007855e044a001c0070006163c2ce800111f10036303849b00fe09c4727400780062574002c2ed0ed9000e3c88005000e003400d8039004e1a441528001016e1e5400180e2804f003401680070076006c01380d3094206ec0028039039a095c023818701460202023c02d000e000407680930c1a009c00d80670b1e1914493893114a220ca01cc07d005b006c00680071d561a440f98077004e001407c80010402011a013c005000e1824006801b05fe00ec0b88e4f000e001417f8078800b01d400386911d5601443048005004e022c0618039010618b426a8b58800b001c03a80930c1a1a440f98eab00a20a940008609001a006c0448b4905e6020c26c80050c4215845438171014e01ca002c0f908ea00140164089800e01d404986911d560144006801b0106022409280f1011e1cfc1858493094a1d1426e879c811f11d424f858f020637ca044c69103e63aac02882a50c12006c169809106ae163c0818c651bca00ec2518d130c420d1c1be8dea810701d403ec00700f300040554075800e3aac08d8eaf0d2207cc07c8001001a006c3c8807700ea2ccc05a4077820e0144152860901c20044041818f000605c203ac007000201d2015c07f09aa187c0154035842607bc11b40078112001c03e402b828a1fe410f820e800f00d4006821b046e07dc003879102d9001e0068035043602fc2eb85bb00ee00ac184800714c901de01a80bf001a086c11c85d70b7609e2003c325000d015e105898b1352039c28785ef0e5900d603e800d014a175c2e289f9019100be531802f042e0a1c16a402f80c6))) (q (q (ReplayFast.packedGroup 4 0x3400d80050012069c015822912a2123453d873d09821ccc72382470c4201241168039002e132c53684dd0c6229cc564400d801a00c400480050006069c0178572801b000c4718573000600c40028009034e00ac5b98b65159a06fc4ee80490072017c40c8101001a2d342658a7116f213740eb400d8f763a9474f400980620034004801b000600a4009881901fe11f40d98a6b0e6a1ccc3478e470dda23ac0078607099e126c0578a8700a6007c40b88df0b46086401a40138012000c0188029001a11f4308801b00263e4c01a85a306d22064535873b088a150c102804e801b002400d80030052009c00680ff1032184423c86250e7a130427284aa801b002400180310052006c013800504ae0f1440c861108f2189439e84c10e66391c2e387a317ba13947c480330b462dfc14181d50f961f1c5f383f70bb615ec01a863107690026018800313ba069c002800d166a20645bc8015007200dc2b984170c2e000c0048013039a238c5b9856502021f440358436802b000c24d8023042607bc11a81fb0029008e30384cf093602bc543820f11c627c4541805305362d32006c003103200c4001800516ca2cd456681a70c2e1394006861f043615ec0cd802304b22de403784770ad2064c42c80dd11ae06fc1fb81ed130a238a006c00313ba) (ReplayFast.packedGroup 3 0x2600282a50fe6001e0008003127a09444184005800a000c3fb893c800b000c0048031001a001405e81a70032026460d872d00160362002c005006200340048003001e006c0d3824700c200640608039045a121c003801d0865003e018800d000a002400181a70032030402680078932016c03081cd1f26001c056802501350036007800d003600c400480050006069c4a88ea3005600bc2468039045203fc53d83fd06a21cd439d868f088610e41d180f900d20562007c00d000600140188009034e00ac114824712a2006c2468a7b0e6a1cf434784c1001e03fc145882113421374393803906a22c5a007c0030062)) (q (ReplayFast.packedGroup 2 0x2b62005c005148100260028940800f0024000800713ba000c3a34009800609ba003c003040d001601080038f1e00140018009000e18a439f801104420c92003c003000a0a94304800912fe001c00880df0059002600180870009001e003800480070014000800300123aac07c893d003624bc49f810b1279) (ReplayFast.packedGroup 0 0x2163c00340018006002c00282e10012000407a4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25803 : (runProg 6 (evenMask 217) (s25803,get4 s25803 0) p25803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h36 h46 h54 h64 h75 h79 h80 h88 h94 h100 h103 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s25803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4679 u114 114) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u114 114),(R (R Z5437 u96 96) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z2047 36),Z6138,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2962 121),Z7771,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4875 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5574 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6434,Z2252,Z2252⟩,Z3469⟩,⟨⟨Z459,(R Z5085 u20 20),Z459,Z459⟩,⟨Z1487,Z5754,Z1487,Z1487⟩,⟨Z2459,(R Z6756 u75 75),Z2459,Z2459⟩,Z3754⟩,⟨⟨(R Z649 u79 79),(R (R Z5302 u114 114) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u36 Z1824 36),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z7078 u80 80),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R Z4177 u20 20)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4731 u124 124) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5476,Z961,Z961⟩,⟨(R u121 Z2112 121),(R Z6200 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),Z7822,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z292,(R Z4924 u96 96),Z292,Z292⟩,⟨(R u57 Z1242 57),(R (R Z5606 u96 96) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6580,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3545⟩,⟨⟨Z486,(R Z5148 u20 20),Z486,Z486⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5784 u117 117) u124 124),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2547 121),Z6878,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3818⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5346 u96 96) u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1842 36),(R Z5972 u80 80),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u54 Z2795 54),(R (R Z7201 u75 75) u80 80),(R u54 Z2795 54),(R u54 Z2795 54)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5504 u117 117) u124 124),Z1044,Z1044⟩,⟨Z2183,Z6280,Z2183,Z2183⟩,Z3325⟩,⟨⟨(R u71 Z321 71),(R Z4975 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5632 u96 96) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2345,Z6628,Z2345,Z2345⟩,Z3606⟩,⟨⟨Z553,(R (R (R Z5188 u20 20) u117 117) u124 124),Z553,Z553⟩,⟨(R u65 Z1695 65),(R (R Z5816 u124 124) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,Z6900,Z2637,Z2637⟩,Z3868⟩,⟨⟨Z777,Z5383,Z777,Z777⟩,⟨(R Z1922 u117 117),(R Z6036 u75 75),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7287 u75 75),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4835 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 (R u24 Z1089 24) 54),(R Z5540 u124 124),(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨Z2236,(R Z6340 u80 80),Z2236,Z2236⟩,Z3388⟩,⟨⟨(R u71 Z367 71),(R Z5044 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1395 28),(R Z5711 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2404,Z6688,Z2404,Z2404⟩,Z3707⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),(R Z5262 u114 114),(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5839 u114 114) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2664,Z7018,Z2664,Z2664⟩,Z4010⟩,⟨⟨(R u65 Z856 65),(R Z5408 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1976 u118 118),Z6092,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7464 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4685 u114 114) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z5454,Z932,Z932⟩,⟨Z2071,Z6150,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7793,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4886,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5578,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2257 36),Z6460,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3473⟩,⟨⟨Z470,(R Z5093 u20 20),Z470,Z470⟩,⟨(R Z1498 u94 94),(R Z5759 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6784 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z653,Z5316,Z653,Z653⟩,⟨(R u36 Z1828 36),(R (R Z5868 u124 124) u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2735,Z7149,Z2735,Z2735⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4755 u20 20) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,(R Z5487 u127 127),Z968,Z968⟩,⟨(R u121 Z2121 121),(R Z6218 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7826,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R Z4948 u117 117),Z296,Z296⟩,⟨(R u121 Z1270 121),(R (R Z5613 u96 96) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z6594,Z2310,Z2310⟩,Z3550⟩,⟨⟨Z492,(R (R Z5156 u20 20) u127 127),Z492,Z492⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5794 u124 124),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u54 Z2566 54),(R Z6886 u80 80),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3833⟩,⟨⟨(R u7 Z710 7),Z5363,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,Z6000,Z1874,Z1874⟩,⟨Z2828,(R Z7258 u75 75),Z2828,Z2828⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4800 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,(R Z5512 u96 96),Z1051,Z1051⟩,⟨Z2188,(R Z6298 u80 80),Z2188,Z2188⟩,Z3352⟩,⟨⟨Z334,(R (R Z4987 u96 96) u117 117),Z334,Z334⟩,⟨(R u28 Z1346 28),(R (R (R Z5639 u96 96) u114 114) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2380 126),Z6640,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3613⟩,⟨⟨Z557,Z5208,Z557,Z557⟩,⟨(R u65 Z1703 65),(R (R Z5824 u114 114) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6920,Z2646,Z2646⟩,Z3882⟩,⟨⟨Z783,(R Z5388 u124 124),Z783,Z783⟩,⟨Z1937,(R Z6044 u80 80),Z1937,Z1937⟩,⟨(R u54 Z2879 54),(R Z7298 u80 80),(R u54 Z2879 54),(R u54 Z2879 54)⟩,(R (R Z4446 u96 96) u114 114)⟩⟩,⟨⟨⟨Z141,Z4856,Z141,Z141⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5553 u114 114),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R Z2240 u75 75),Z6352,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R Z5050 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1404 28),(R Z5738 u114 114),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2415,Z6700,Z2415,Z2415⟩,Z3713⟩,⟨⟨Z615,(R Z5271 u114 114),Z615,Z615⟩,⟨(R u36 Z1773 36),(R Z5847 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2668,Z7031,Z2668,Z2668⟩,Z4058⟩,⟨⟨Z882,(R (R Z5414 u117 117) u127 127),Z882,Z882⟩,⟨(R u7 Z1987 7),Z6100,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),(R Z7470 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4702 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5462 u124 124),Z943,Z943⟩,⟨(R (R Z2078 u100 100) u103 103),Z6166,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z7804,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z269,(R Z4891 u114 114),Z269,Z269⟩,⟨(R Z1177 u88 88),(R (R Z5582 u117 117) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2261,Z6476,Z2261,Z2261⟩,Z3501⟩,⟨⟨Z477,(R (R Z5116 u20 20) u96 96),Z477,Z477⟩,⟨Z1560,(R Z5773 u127 127),Z1560,Z1560⟩,⟨Z2485,(R Z6789 u80 80),Z2485,Z2485⟩,Z3780⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5326 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1832 36),(R (R Z5872 u124 124) u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7164,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4762 u20 20) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1006,(R Z5494 u114 114),Z1006,Z1006⟩,⟨(R u121 Z2128 121),(R Z6236 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7831,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4955,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),(R Z5618 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6608,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3583⟩,⟨⟨Z518,(R (R Z5161 u20 20) u117 117),Z518,Z518⟩,⟨(R u28 (R u24 Z1623 24) 28),(R (R Z5803 u114 114) u117 117),(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,⟨(R Z2584 u58 58),Z6892,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5371 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z6016,Z1893,Z1893⟩,⟨Z2837,(R Z7265 u75 75),Z2837,Z2837⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4813 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R Z5516 u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2210,(R Z6316 u80 80),Z2210,Z2210⟩,Z3372⟩,⟨⟨(R u7 Z339 7),(R Z5015 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1378,(R (R Z5643 u96 96) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z6656,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z564,(R Z5221 u127 127),Z564,Z564⟩,⟨(R u36 Z1723 36),Z5829,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,Z6927,Z2655,Z2655⟩,(R Z3959 u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5397 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6056,Z1954,Z1954⟩,⟨(R u24 Z2897 24),Z7388,(R u24 Z2897 24),(R u24 Z2897 24)⟩,(R (R Z4454 u96 96) u117 117)⟩⟩,⟨⟨⟨Z184,(R Z4862 u114 114),Z184,Z184⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5562 u117 117),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u36 Z2244 36),Z6392,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R Z5055 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1413 28),Z5744,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2427,Z6710,Z2427,Z2427⟩,Z3719⟩,⟨⟨Z623,(R Z5286 u114 114),Z623,Z623⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5854 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2674 36),(R Z7041 u75 75),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4107 u117 117)⟩,⟨⟨Z892,Z5420,Z892,Z892⟩,⟨(R u7 Z1995 7),(R Z6110 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z7482 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4714 u117 117) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z5469 u117 117),Z950,Z950⟩,⟨(R u57 Z2089 57),(R (R Z6176 u75 75) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),Z7812,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z288,(R (R Z4908 u20 20) u96 96),Z288,Z288⟩,⟨(R u24 Z1206 24),(R Z5598 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2275,Z6492,Z2275,Z2275⟩,Z3517⟩,⟨⟨Z481,(R (R (R Z5123 u20 20) u96 96) u117 117),Z481,Z481⟩,⟨Z1576,(R (R Z5777 u114 114) u124 124),Z1576,Z1576⟩,⟨(R (R Z2505 u80 80) u128 128),Z6849,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3789⟩,⟨⟨Z683,(R Z5342 u96 96),Z683,Z683⟩,⟨(R u36 Z1836 36),Z5960,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7193 u75 75) u80 80),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4782 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5498 u114 114) u127 127),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6264,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,Z7849,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4966 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1291 28),(R Z5625 u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2336,Z6616,Z2336,Z2336⟩,Z3591⟩,⟨⟨Z548,(R (R Z5178 u20 20) u114 114),Z548,Z548⟩,⟨(R u1 Z1672 1),(R Z5809 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z6896,Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R Z5378 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨Z2850,(R Z7274 u75 75),Z2850,Z2850⟩,Z4377⟩⟩,⟨⟨⟨Z88,(R Z4830 u96 96),Z88,Z88⟩,⟨(R u24 Z1077 24),(R (R Z5520 u96 96) u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2221,(R Z6328 u80 80),Z2221,Z2221⟩,Z3382⟩,⟨⟨(R u7 Z343 7),(R Z5036 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5648 u96 96) u117 117) u124 124),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u126 Z2394 126),Z6672,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3656⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R Z5241 u96 96) u114 114),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨Z1756,(R (R Z5834 u117 117) u127 127),Z1756,Z1756⟩,⟨Z2660,(R Z6937 u80 80),Z2660,Z2660⟩,(R Z3980 u20 20)⟩,⟨⟨(R u65 Z849 65),(R (R Z5404 u114 114) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z7457 u80 80),(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩,(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4868,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u7 Z1141 7),(R Z5568 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6420,Z2248,Z2248⟩,Z3451⟩,⟨⟨Z440,(R (R Z5069 u20 20) u117 117),Z440,Z440⟩,⟨Z1461,(R (R Z5748 u117 117) u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6733 u80 80),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3737⟩,⟨⟨Z635,(R Z5298 u114 114),Z635,Z635⟩,⟨(R u36 Z1820 36),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2683 36),Z7059,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4134 u20 20)⟩,⟨⟨Z904,(R Z5429 u124 124),Z904,Z904⟩,⟨(R u36 Z2035 36),Z6120,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2958 121),Z7601,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4658 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4680 u114 114) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u114 114),(R (R Z5439 u96 96) u117 117),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z2048 36),Z6142,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2963 121),Z7774,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5575 u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2253 36),Z6436,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3470⟩,⟨⟨Z461,(R (R Z5086 u20 20) u124 124),Z461,Z461⟩,⟨Z1490,(R Z5755 u114 114),Z1490,Z1490⟩,⟨Z2461,(R Z6757 u75 75),Z2461,Z2461⟩,Z3756⟩,⟨⟨Z650,(R Z5307 u117 117),Z650,Z650⟩,⟨(R u36 Z1825 36),(R (R Z5864 u117 117) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u54 Z2720 54),(R Z7079 u80 80),(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4179 u20 20)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4733 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,(R Z5477 u117 117),Z964,Z964⟩,⟨(R u121 Z2115 121),(R Z6208 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7823,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z293,(R Z4933 u117 117),Z293,Z293⟩,⟨(R u57 Z1248 57),(R Z5608 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6584,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3546⟩,⟨⟨Z487,(R Z5150 u20 20),Z487,Z487⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5785 u117 117) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6879,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R Z703 u94 94),(R Z5347 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1844 36),Z5980,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,(R Z7223 u75 75),Z2825,Z2825⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4795 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5505 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2185,Z6288,Z2185,Z2185⟩,Z3326⟩,⟨⟨(R u71 Z325 71),(R Z4978 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1339 u94 94),(R (R Z5634 u96 96) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,Z6632,Z2346,Z2346⟩,Z3609⟩,⟨⟨(R u28 Z554 28),(R (R Z5190 u20 20) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1698 65),Z5820,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,(R Z6910 u75 75),Z2638,Z2638⟩,Z3875⟩,⟨⟨Z779,(R Z5384 u114 114),Z779,Z779⟩,⟨(R (R Z1923 u103 103) u117 117),Z6038,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7288 u75 75),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4837 u96 96) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5541 u127 127),Z1108,Z1108⟩,⟨(R Z2237 u75 75),(R Z6342 u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3390⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R (R Z5045 u114 114) u124 124),(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨(R u28 Z1398 28),Z5712,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2406,Z6690,Z2406,Z2406⟩,Z3708⟩,⟨⟨Z599,(R Z5264 u117 117),Z599,Z599⟩,⟨Z1765,(R Z5840 u114 114),Z1765,Z1765⟩,⟨Z2665,Z7021,Z2665,Z2665⟩,(R Z4026 u114 114)⟩,⟨⟨Z859,(R Z5411 u127 127),Z859,Z859⟩,⟨(R u7 Z1981 7),Z6094,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7465 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4686 u114 114) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R Z5458 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2072,Z6154,Z2072,Z2072⟩,⟨Z3018,Z7798,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4887 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5579 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6464,Z2258,Z2258⟩,Z3488⟩,⟨⟨Z472,(R (R Z5096 u20 20) u114 114),Z472,Z472⟩,⟨Z1553,(R Z5768 u114 114),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6785 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z654,Z5320,Z654,Z654⟩,⟨(R u36 Z1829 36),(R (R Z5869 u117 117) u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2745 u61 61),Z7153,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4201 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4757 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5488 u114 114),Z969,Z969⟩,⟨(R u121 Z2123 121),(R Z6220 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3198 126),Z7827,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z297,(R Z4951 u127 127),Z297,Z297⟩,⟨(R u121 Z1271 121),(R Z5614 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6596,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z514,(R Z5157 u20 20),Z514,Z514⟩,⟨(R u28 (R u24 Z1611 24) 28),(R Z5795 u127 127),(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨(R u54 Z2572 54),Z6887,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3835⟩,⟨⟨(R u7 Z713 7),(R Z5367 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z6004,Z1879,Z1879⟩,⟨Z2830,(R Z7260 u75 75),Z2830,Z2830⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4807 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,(R Z5513 u96 96),Z1054,Z1054⟩,⟨Z2189,(R Z6300 u80 80),Z2189,Z2189⟩,Z3353⟩,⟨⟨(R u7 Z335 7),(R Z4988 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1347 28),(R (R Z5640 u96 96) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2382 126),Z6644,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨(R u28 Z558 28),(R Z5209 u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1704 65),(R Z5825 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z6923,Z2648,Z2648⟩,Z3883⟩,⟨⟨Z811,(R Z5391 u114 114),Z811,Z811⟩,⟨(R u54 Z1940 54),Z6048,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u54 (R u24 Z2882 24) 54),Z7373,(R u54 (R u24 Z2882 24) 54),(R u54 (R u24 Z2882 24) 54)⟩,(R (R Z4447 u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4857 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5558 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2241 u75 75),Z6356,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R Z5051 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1406 28),(R (R Z5739 u114 114) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2420,Z6702,Z2420,Z2420⟩,Z3715⟩,⟨⟨Z618,(R Z5273 u117 117),Z618,Z618⟩,⟨Z1791,(R (R Z5848 u117 117) u124 124),Z1791,Z1791⟩,⟨(R u36 Z2669 36),Z7032,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4062⟩,⟨⟨Z884,(R Z5416 u127 127),Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z6102 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z7472 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4706 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z945,(R Z5463 u127 127),Z945,Z945⟩,⟨(R (R Z2079 u100 100) u103 103),Z6168,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3022 57),Z7808,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z270,(R (R Z4892 u114 114) u124 124),Z270,Z270⟩,⟨(R u24 Z1197 24),(R (R Z5583 u117 117) u127 127),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u36 Z2262 36),Z6480,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3503⟩,⟨⟨Z478,(R (R Z5118 u20 20) u96 96),Z478,Z478⟩,⟨Z1565,(R Z5774 u114 114),Z1565,Z1565⟩,⟨Z2491,(R Z6791 u80 80),Z2491,Z2491⟩,Z3782⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5334 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1833 36),Z5954,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7166,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4764 u20 20) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1012,(R (R Z5495 u114 114) u117 117),Z1012,Z1012⟩,⟨Z2151,Z6244,Z2151,Z2151⟩,⟨(R (R Z3233 u61 61) u64 64),Z7843,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4960 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),(R (R Z5619 u96 96) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6610,Z2325,Z2325⟩,Z3585⟩,⟨⟨Z519,(R (R Z5163 u20 20) u124 124),Z519,Z519⟩,⟨Z1659,(R Z5804 u114 114),Z1659,Z1659⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u7 Z720 7),Z5373,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨Z2839,(R Z7267 u75 75),Z2839,Z2839⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4825 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R (R Z5517 u96 96) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2213,(R Z6318 u80 80),Z2213,Z2213⟩,Z3373⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z5017 u117 117),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1385,(R (R Z5645 u96 96) u124 124),Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z6660,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩,⟨⟨(R u28 Z565 28),(R Z5222 u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u36 Z1724 36),(R Z5831 u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2657,Z6929,Z2657,Z2657⟩,Z3974⟩,⟨⟨(R u65 Z840 65),(R Z5399 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6066,Z1955,Z1955⟩,⟨Z2910,Z7392,Z2910,Z2910⟩,(R (R Z4456 u96 96) u117 117)⟩⟩,⟨⟨⟨Z188,(R Z4864 u117 117),Z188,Z188⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5563,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2245,Z6400,Z2245,Z2245⟩,Z3443⟩,⟨⟨(R u65 Z430 65),(R (R Z5060 u20 20) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5745 u124 124),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2428,Z6712,Z2428,Z2428⟩,Z3722⟩,⟨⟨Z625,(R Z5288 u117 117),Z625,Z625⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5855 u114 114) u124 124),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2677,(R Z7046 u75 75),Z2677,Z2677⟩,(R Z4114 u124 124)⟩,⟨⟨Z895,Z5423,Z895,Z895⟩,⟨(R u7 Z1996 7),(R Z6112 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7484 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4716 u117 117) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z952,(R Z5471 u124 124),Z952,Z952⟩,⟨(R u57 Z2091 57),(R Z6180 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),Z7813,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,(R Z4911 u20 20),Z289,Z289⟩,⟨(R u24 (R Z1207 u20 20) 24),(R (R Z5602 u96 96) u114 114),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2281,Z6570,Z2281,Z2281⟩,Z3519⟩,⟨⟨Z482,(R (R (R Z5126 u20 20) u96 96) u127 127),Z482,Z482⟩,⟨Z1577,(R (R Z5778 u114 114) u127 127),Z1577,Z1577⟩,⟨(R (R Z2506 u80 80) u128 128),Z6851,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3805⟩,⟨⟨Z685,(R Z5343 u96 96),Z685,Z685⟩,⟨(R u36 Z1837 36),(R Z5964 u75 75),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7194 u75 75) u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4788,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5499 u117 117),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2171,Z6268,Z2171,Z2171⟩,Z3321⟩,⟨⟨(R u7 Z317 7),Z4968,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1302 28),(R (R Z5626 u96 96) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2339,Z6618,Z2339,Z2339⟩,Z3594⟩,⟨⟨(R u28 Z549 28),(R (R Z5180 u20 20) u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1689 65),(R Z5810 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩,Z3862⟩,⟨⟨Z770,Z5379,Z770,Z770⟩,⟨(R Z1919 u103 103),Z6030,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2858,(R Z7277 u75 75),Z2858,Z2858⟩,Z4389⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4832 u96 96) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 Z1079 24),Z5534,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2223,(R Z6332 u80 80),Z2223,Z2223⟩,Z3384⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z5038 u117 117),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R (R Z5649 u96 96) u117 117) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2396,Z6674,Z2396,Z2396⟩,Z3663⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5242 u96 96),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5836 u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2661,Z7009,Z2661,Z2661⟩,Z3982⟩,⟨⟨(R u65 Z851 65),(R Z5405 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1971 u118 118),Z6084,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7459 u80 80),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4869,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u7 Z1143 7),(R Z5571 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6424,Z2249,Z2249⟩,Z3452⟩,⟨⟨Z452,(R (R Z5075 u20 20) u96 96),Z452,Z452⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5750 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6736,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3738⟩,⟨⟨Z644,(R (R Z5299 u114 114) u117 117),Z644,Z644⟩,⟨(R u36 Z1821 36),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2699,(R Z7070 u80 80),Z2699,Z2699⟩,(R (R Z4139 u20 20) u96 96)⟩,⟨⟨Z907,(R Z5432 u96 96),Z907,Z907⟩,⟨Z2038,Z6124,Z2038,Z2038⟩,⟨(R u121 Z2959 121),Z7628,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4674 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4682 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5441 u96 96) u124 124),Z917,Z917⟩,⟨Z2054,Z6144,Z2054,Z2054⟩,⟨(R u121 Z2964 121),Z7777,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4882 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5576 u114 114) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z6440,Z2254,Z2254⟩,Z3471⟩,⟨⟨Z467,(R (R Z5089 u20 20) u96 96),Z467,Z467⟩,⟨(R Z1495 u94 94),(R Z5757 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2463,(R Z6759 u75 75),Z2463,Z2463⟩,Z3758⟩,⟨⟨(R Z651 u79 79),(R (R Z5308 u117 117) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u36 Z1826 36),(R (R Z5865 u117 117) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u54 Z2722 54),Z7114,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R Z4182 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4745 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z5482 u114 114),Z966,Z966⟩,⟨(R u121 Z2117 121),(R Z6212 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7824,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4938,Z294,Z294⟩,⟨(R u121 Z1265 121),(R Z5610 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6588,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3547⟩,⟨⟨Z488,(R (R Z5151 u20 20) u114 114),Z488,Z488⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5788 u124 124) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6884 u75 75),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3824⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5348 u96 96) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨Z2826,(R Z7234 u75 75),Z2826,Z2826⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4796,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,(R (R Z5508 u124 124) u127 127),Z1047,Z1047⟩,⟨Z2186,Z6292,Z2186,Z2186⟩,Z3337⟩,⟨⟨(R u71 Z328 71),(R Z4983 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5636 u96 96) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2347,Z6636,Z2347,Z2347⟩,Z3610⟩,⟨⟨Z555,(R Z5202 u114 114),Z555,Z555⟩,⟨(R u65 Z1700 65),(R Z5821 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R Z6913 u75 75),Z2643,Z2643⟩,Z3880⟩,⟨⟨Z780,Z5385,Z780,Z780⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7289 u75 75),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4852,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5545 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2238 u75 75),(R Z6344 u80 80),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3413⟩,⟨⟨Z387,(R (R Z5046 u114 114) u127 127),Z387,Z387⟩,⟨(R u28 Z1400 28),(R Z5723 u124 124),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2407,Z6692,Z2407,Z2407⟩,Z3710⟩,⟨⟨Z603,Z5265,Z603,Z603⟩,⟨(R u36 Z1770 36),(R (R Z5841 u114 114) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2666,Z7027,Z2666,Z2666⟩,Z4032⟩,⟨⟨Z864,(R Z5412 u117 117),Z864,Z864⟩,⟨(R u7 Z1984 7),Z6096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7466 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4687 u114 114) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5460 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2076,Z6158,Z2076,Z2076⟩,⟨(R u57 Z3019 57),Z7799,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,(R Z4888 u127 127),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5580 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),Z6468,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3498⟩,⟨⟨Z473,(R (R Z5098 u20 20) u117 117),Z473,Z473⟩,⟨Z1554,(R Z5770 u117 117),Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6786 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z657,(R Z5321 u114 114),Z657,Z657⟩,⟨(R u36 Z1830 36),(R (R Z5870 u117 117) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7157,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4759 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5490 u117 117),Z999,Z999⟩,⟨(R u121 Z2125 121),(R Z6224 u75 75),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z7828,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z298,Z4952,Z298,Z298⟩,⟨(R u121 Z1274 121),(R (R Z5615 u96 96) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6600,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z515,(R Z5158 u20 20),Z515,Z515⟩,⟨(R u28 Z1612 28),(R Z5800 u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2576,Z6888,Z2576,Z2576⟩,Z3837⟩,⟨⟨(R u7 Z714 7),(R Z5369 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨Z2833,(R Z7261 u75 75),Z2833,Z2833⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4809 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z5514 u96 96),Z1070,Z1070⟩,⟨Z2198,(R Z6304 u80 80),Z2198,Z2198⟩,Z3355⟩,⟨⟨(R u7 Z336 7),(R (R Z4990 u96 96) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2384 126),Z6648,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R u28 Z560 28),(R Z5216 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1706,(R (R Z5826 u114 114) u124 124),Z1706,Z1706⟩,⟨Z2649,Z6924,Z2649,Z2649⟩,Z3885⟩,⟨⟨(R u1 Z814 1),(R Z5393 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u24 Z2885 24),Z7378,(R u24 Z2885 24),(R u24 Z2885 24)⟩,(R (R Z4448 u96 96) u114 114)⟩⟩,⟨⟨⟨Z179,Z4859,Z179,Z179⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5559,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R (R Z5052 u117 117) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1407 28),(R Z5740 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2423,Z6704,Z2423,Z2423⟩,Z3716⟩,⟨⟨Z620,(R Z5279 u114 114),Z620,Z620⟩,⟨Z1805,(R (R Z5849 u117 117) u127 127),Z1805,Z1805⟩,⟨Z2671,Z7033,Z2671,Z2671⟩,(R Z4069 u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z5417 u124 124) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6104 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R Z7473 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4710 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z947,Z5466,Z947,Z947⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6172 u75 75),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z3029 57),Z7809,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z271,(R (R Z4899 u117 117) u124 124),Z271,Z271⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5585 u127 127),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2269,Z6484,Z2269,Z2269⟩,Z3505⟩,⟨⟨Z479,(R (R Z5120 u20 20) u96 96),Z479,Z479⟩,⟨Z1566,(R (R Z5775 u114 114) u117 117),Z1566,Z1566⟩,⟨(R (R Z2503 u80 80) u128 128),Z6809,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3784⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5336 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1834 36),Z5956,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7167,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4254⟩⟩,⟨⟨⟨Z35,(R (R Z4767 u20 20) u127 127),Z35,Z35⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5496 u114 114),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6248,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7844,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4962 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R Z5620 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,Z6612,Z2330,Z2330⟩,Z3586⟩,⟨⟨Z546,(R (R Z5164 u20 20) u127 127),Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R Z5805 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,Z6894,Z2619,Z2619⟩,Z3859⟩,⟨⟨(R u7 Z722 7),Z5375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1895,Z6022,Z1895,Z1895⟩,⟨Z2843,(R Z7268 u75 75),Z2843,Z2843⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4827 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R Z5518 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2217,(R Z6320 u80 80),Z2217,Z2217⟩,Z3375⟩,⟨⟨(R u7 Z341 7),(R Z5019 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5646 u96 96) u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u126 Z2391 126),Z6664,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨(R u28 Z566 28),Z5227,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u36 Z1726 36),(R Z5832 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2658,Z6931,Z2658,Z2658⟩,Z3976⟩,⟨⟨(R u65 Z843 65),(R Z5401 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7453 u80 80),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R Z4457 u96 96)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4865,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5565 u127 127),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2246,Z6404,Z2246,Z2246⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z5066 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5746 u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6713,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3733⟩,⟨⟨Z631,(R Z5292 u114 114),Z631,Z631⟩,⟨(R Z1817 u103 103),(R (R Z5856 u114 114) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u36 Z2678 36),(R Z7052 u75 75),(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4116 u124 124)⟩,⟨⟨Z901,(R Z5425 u114 114),Z901,Z901⟩,⟨(R u7 Z1997 7),Z6116,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7597,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4719 u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z5474,Z956,Z956⟩,⟨(R u57 Z2093 57),(R Z6184 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3058 121),Z7814,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z290,(R (R Z4915 u20 20) u114 114),Z290,Z290⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5604 u96 96) u117 117),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6572,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3521⟩,⟨⟨Z483,(R (R Z5142 u20 20) u114 114),Z483,Z483⟩,⟨Z1579,(R Z5781 u124 124),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5344 u96 96),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1838 36),Z5968,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7195 u75 75) u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5502 u127 127),Z1023,Z1023⟩,⟨Z2175,Z6272,Z2175,Z2175⟩,Z3322⟩,⟨⟨(R u71 Z318 71),Z4971,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5628 u96 96) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2342,Z6620,Z2342,Z2342⟩,Z3595⟩,⟨⟨Z551,(R (R (R Z5181 u20 20) u114 114) u124 124),Z551,Z551⟩,⟨(R u65 Z1692 65),(R (R Z5812 u117 117) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6898,Z2634,Z2634⟩,Z3863⟩,⟨⟨Z771,(R Z5380 u124 124),Z771,Z771⟩,⟨(R (R Z1920 u103 103) u117 117),Z6032,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7283 u75 75),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4833 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 (R u24 Z1080 24) 54),(R Z5538 u117 117),(R u54 (R u24 Z1080 24) 54),(R u54 (R u24 Z1080 24) 54)⟩,⟨Z2226,(R Z6334 u80 80),Z2226,Z2226⟩,Z3385⟩,⟨⟨(R u71 Z361 71),(R Z5042 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5651 u96 96) u127 127),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2401,Z6676,Z2401,Z2401⟩,Z3670⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R (R Z5243 u96 96) u117 117),(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5837 u124 124) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2662,Z7012,Z2662,Z2662⟩,Z3986⟩,⟨⟨(R u65 Z853 65),(R (R Z5406 u114 114) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1974 u118 118),Z6086,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),(R Z7461 u80 80),(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩,(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5572 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2250 36),Z6428,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3454⟩,⟨⟨Z453,(R (R Z5082 u20 20) u114 114),Z453,Z453⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5751 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z6749 u75 75) u80 80),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3739⟩,⟨⟨(R Z646 u79 79),(R Z5300 u114 114),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u36 Z1822 36),(R (R Z5860 u114 114) u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7073 u80 80),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4150 u20 20)⟩,⟨⟨Z911,(R Z5435 u96 96),Z911,Z911⟩,⟨(R u36 Z2041 36),Z6134,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2960 121),Z7672,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4675 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4683 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R (R Z5442 u96 96) u127 127),Z928,Z928⟩,⟨Z2070,Z6148,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7791,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4885 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5577 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),Z6448,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3472⟩,⟨⟨Z469,(R Z5091 u20 20),Z469,Z469⟩,⟨(R Z1496 u94 94),Z5758,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2472,(R Z6760 u75 75),Z2472,Z2472⟩,Z3759⟩,⟨⟨Z652,(R (R Z5309 u117 117) u127 127),Z652,Z652⟩,⟨(R u36 Z1827 36),(R Z5866 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u54 Z2729 54),Z7137,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4747 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5484 u117 117),Z967,Z967⟩,⟨(R u121 Z2119 121),(R Z6216 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7825,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z295,(R Z4946 u114 114),Z295,Z295⟩,⟨(R u121 Z1268 121),(R (R Z5611 u96 96) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,Z3548⟩,⟨⟨Z491,(R (R Z5153 u20 20) u117 117),Z491,Z491⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5790 u114 114),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u54 Z2561 54),Z6885,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5349 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1873,Z5996,Z1873,Z1873⟩,⟨Z2827,(R Z7257 u75 75),Z2827,Z2827⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5510 u96 96),Z1049,Z1049⟩,⟨Z2187,(R Z6296 u80 80),Z2187,Z2187⟩,Z3351⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z4985 u96 96) u114 114),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1341,(R (R Z5638 u96 96) u114 114),Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z6638,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3611⟩,⟨⟨(R u28 Z556 28),(R Z5204 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1701 65),(R Z5823 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6916 u75 75),Z2645,Z2645⟩,Z3881⟩,⟨⟨Z782,(R Z5386 u117 117),Z782,Z782⟩,⟨Z1928,(R Z6042 u80 80),Z1928,Z1928⟩,⟨Z2878,(R Z7295 u80 80),Z2878,Z2878⟩,(R (R Z4445 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4853 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5547 u117 117),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R Z2239 u75 75),(R Z6348 u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R Z5047 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1401 28),(R Z5730 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2413,Z6696,Z2413,Z2413⟩,Z3712⟩,⟨⟨Z609,(R Z5266 u124 124),Z609,Z609⟩,⟨(R u36 Z1771 36),(R Z5845 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2667,Z7030,Z2667,Z2667⟩,(R Z4042 u124 124)⟩,⟨⟨Z873,(R (R Z5413 u117 117) u124 124),Z873,Z873⟩,⟨(R u7 Z1986 7),Z6098,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7469 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4695 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5461,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6160,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3020 57),Z7802,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,(R Z4889 u114 114),Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5581 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),Z6472,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3500⟩,⟨⟨Z476,(R (R Z5111 u20 20) u117 117),Z476,Z476⟩,⟨Z1557,(R Z5772 u124 124),Z1557,Z1557⟩,⟨Z2482,(R Z6788 u80 80),Z2482,Z2482⟩,Z3776⟩,⟨⟨Z663,(R Z5323 u117 117),Z663,Z663⟩,⟨(R u36 Z1831 36),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7163,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4761 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R Z5492 u124 124),Z1000,Z1000⟩,⟨(R u121 Z2126 121),(R Z6232 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7829,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z306 7),(R Z4953 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R (R Z5616 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6604,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3581⟩,⟨⟨Z517,(R (R Z5159 u20 20) u114 114),Z517,Z517⟩,⟨(R u24 Z1614 24),(R Z5802 u114 114),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u54 Z2579 54),Z6889,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),Z5370,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨Z2836,(R Z7263 u75 75),Z2836,Z2836⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4812 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R (R Z5515 u96 96) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2207,(R Z6314 u80 80),Z2207,Z2207⟩,Z3357⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z5010 u124 124),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1358,(R (R (R Z5642 u96 96) u114 114) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z6652,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨(R u28 Z563 28),(R Z5218 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1712,(R Z5828 u117 117),Z1712,Z1712⟩,⟨Z2652,Z6925,Z2652,Z2652⟩,(R Z3951 u114 114)⟩,⟨⟨(R u1 Z817 1),Z5394,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1952,Z6052,Z1952,Z1952⟩,⟨(R u24 Z2888 24),Z7382,(R u24 Z2888 24),(R u24 Z2888 24)⟩,(R (R Z4453 u96 96) u117 117)⟩⟩,⟨⟨⟨Z181,Z4861,Z181,Z181⟩,⟨Z1129,Z5561,Z1129,Z1129⟩,⟨Z2243,Z6376,Z2243,Z2243⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R (R Z5053 u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1410 28),(R (R Z5741 u114 114) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2425,Z6708,Z2425,Z2425⟩,Z3718⟩,⟨⟨Z621,(R Z5281 u117 117),Z621,Z621⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5852 u124 124) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2672 36),(R (R Z7038 u75 75) u80 80),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4082⟩,⟨⟨Z891,(R Z5418 u96 96),Z891,Z891⟩,⟨(R u7 Z1993 7),Z6108,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z7479 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4711 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5467 u114 114),Z948,Z948⟩,⟨(R u57 Z2086 57),(R (R Z6174 u75 75) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z7811,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,(R Z4907 u20 20),Z287,Z287⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z5586 u124 124) u127 127),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2272,Z6488,Z2272,Z2272⟩,Z3506⟩,⟨⟨Z480,(R (R (R Z5121 u20 20) u96 96) u114 114),Z480,Z480⟩,⟨Z1574,(R Z5776 u114 114),Z1574,Z1574⟩,⟨(R (R Z2504 u80 80) u128 128),Z6848,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3786⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5341 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1835 36),Z5958,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7168,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4778 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5497 u114 114) u124 124),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6260,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z7845,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),(R Z4965 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1290 28),(R (R Z5621 u96 96) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2334,Z6614,Z2334,Z2334⟩,Z3589⟩,⟨⟨Z547,(R (R Z5172 u20 20) u114 114),Z547,Z547⟩,⟨(R u1 Z1666 1),(R Z5807 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z6895,Z2620,Z2620⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R Z5376 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z6024,Z1897,Z1897⟩,⟨Z2848,(R Z7273 u75 75),Z2848,Z2848⟩,(R Z4369 u96 96)⟩⟩,⟨⟨⟨Z87,(R Z4828 u96 96),Z87,Z87⟩,⟨Z1076,(R (R Z5519 u96 96) u124 124),Z1076,Z1076⟩,⟨Z2220,(R Z6324 u80 80),Z2220,Z2220⟩,Z3378⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5032 u117 117),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1389 u92 92),(R (R Z5647 u96 96) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),Z6668,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3653⟩,⟨⟨Z587,(R Z5231 u117 117),Z587,Z587⟩,⟨Z1743,(R (R Z5833 u117 117) u124 124),Z1743,Z1743⟩,⟨Z2659,(R Z6934 u80 80),Z2659,Z2659⟩,(R Z3978 u20 20)⟩,⟨⟨(R u65 Z845 65),(R Z5403 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6076,Z1959,Z1959⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z7456 u80 80),(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩,(R (R Z4461 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4866 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5566 u114 114),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u36 Z2247 36),Z6416,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3446⟩,⟨⟨(R Z436 u75 75),(R (R Z5067 u20 20) u114 114),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1447,(R Z5747 u117 117),Z1447,Z1447⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6731 u75 75),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3735⟩,⟨⟨Z632,(R Z5294 u117 117),Z632,Z632⟩,⟨(R u36 Z1819 36),(R (R Z5857 u114 114) u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2680 36),Z7056,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4130 u20 20)⟩,⟨⟨Z902,(R Z5427 u117 117),Z902,Z902⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7598,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4730 u124 124) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R Z5475 u114 114),Z958,Z958⟩,⟨(R u57 Z2095 57),(R Z6188 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7818,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,Z4923,Z291,Z291⟩,⟨Z1235,(R Z5605 u96 96),Z1235,Z1235⟩,⟨(R Z2291 u124 124),Z6576,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3522⟩,⟨⟨Z485,(R (R Z5144 u20 20) u117 117),Z485,Z485⟩,⟨Z1590,(R Z5783 u117 117),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6865,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3817⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5345 u96 96),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1839 36),(R Z5970 u80 80),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7198 u75 75) u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4793 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5503 u117 117),Z1032,Z1032⟩,⟨Z2177,Z6276,Z2177,Z2177⟩,Z3323⟩,⟨⟨(R u71 Z319 71),(R Z4973 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5631 u96 96) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,Z3596⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5182 u20 20) u114 114) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1694 65),(R (R Z5813 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6899,Z2635,Z2635⟩,Z3866⟩,⟨⟨Z774,(R Z5381 u127 127),Z774,Z774⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z6034 u75 75),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z7286 u75 75),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4834 u96 96) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1088 24),Z5539,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2232,(R Z6336 u80 80),Z2232,Z2232⟩,Z3386⟩,⟨⟨(R u71 Z364 71),(R (R Z5043 u114 114) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1393 u75 75),(R (R (R Z5652 u96 96) u124 124) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2402,Z6680,Z2402,Z2402⟩,Z3689⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5258,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5838 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2663,Z7017,Z2663,Z2663⟩,Z3990⟩,⟨⟨(R u65 Z854 65),(R (R Z5407 u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1975 u118 118),Z6090,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),(R Z7463 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4874 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5573 u114 114) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2251 36),Z6432,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3458⟩,⟨⟨Z456,(R (R Z5084 u20 20) u117 117),Z456,Z456⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5752 u124 124) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,(R Z6755 u75 75),Z2454,Z2454⟩,Z3741⟩,⟨⟨(R Z647 u79 79),(R (R Z5301 u114 114) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u36 Z1823 36),(R (R Z5861 u114 114) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z7077 u80 80),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,(R Z4154 u20 20)⟩,⟨⟨(R Z913 u114 114),(R Z5436 u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z2042 36),Z6136,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),Z7769,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4678 u114 114) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25803 ok25803)
