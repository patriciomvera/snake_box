import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810731504870522904) (lf 882782497342226444) (lf 57349)) (node (lf 2617548835) (lf 1008889886260592664) (lf 2617548835) (lf 2617548835)) (node (lf 7047012361) (lf 954862083089530932) (lf 7047012361) (lf 7047012361)) (node (lf 61030076833871) (lf 1130534358286712852) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 864785690750451723) (lf 8191327227616722354196) (lf 221195)) (node (lf 97318390243469) (lf 918820093004709916) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 954868679756480570) (lf 6510223437) (lf 6510223437)) (node (lf 136356019486902) (lf 1130500274902138922) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1812127763) (lf 963886874261880843) (lf 8781650062872800903194) (lf 1812127763)) (node (lf 12148048020) (lf 112163071557696) (lf 12148048020) (lf 12148048020)) (node (lf 66526963769429) (lf 963882476483821644) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 8781280757807751200776) (lf 3522845) (lf 3522845))) (node (node (lf 118757524668552) (lf 774702702684110872) (lf 7305793455477668479024) (lf 118757524668552)) (node (lf 106115691372719) (lf 1008900880973905964) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457250336) (lf 131948912394342) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490135) (lf 855758701360300040) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335429) (lf 810733698323546123) (lf 7969849200743446724620) (lf 1335429)) (node (lf 1315075282931302404) (lf 10469818396) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979639883) (lf 1080962874132447284) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577312605488510992464) (lf 1130493676758532122) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293049477) (lf 100059450884103) (lf 855775192826560534) (lf 95118293049477)) (node (lf 7449600047) (lf 1080949679992946716) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 123151745499194) (lf 1744981) (lf 1744981)) (node (lf 7449862207) (lf 138000521101360) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516071190675) (lf 117654858416139) (lf 891820483057057824) (lf 99516071190675)) (node (lf 135252682399922) (lf 136353133035596) (lf 135252682399922) (lf 135252682399922)) (node (lf 123709622493337) (lf 1117004865827815500) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195179) (lf 891787497707847688) (lf 3195179) (lf 3195179))) (node (node (lf 86871821664394) (lf 810731502655930392) (lf 8560181067388035842110) (lf 86871821664394)) (node (lf 12953567408) (lf 7896161321232462676012) (lf 12953567408) (lf 12953567408)) (node (lf 15571108004) (lf 138003608412254) (lf 15571108004) (lf 15571108004)) (node (lf 3359079) (lf 8781541966586139164680) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 12214255627) (lf 855765297221779476) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 7084360458003596869660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928551710789) (lf 8265006136212335362102) (lf 59928551710789) (lf 59928551710789)) (node (lf 811091) (lf 138000520839200) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 112155286781963) (lf 972885277557686294) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 100067638165556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573102740) (lf 918839883945574464) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3383707) (lf 1130525565414785092) (lf 3383707) (lf 3383707))) (node (node (lf 7822122132367603810436) (lf 131950724382822) (lf 8191327236412815376420) (lf 7822122132367603810436)) (node (lf 1405189058732671000) (lf 868442) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1558295504352788506) (lf 8855446078252865290324) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 891787497707929608) (lf 3440955) (lf 3440955))) (node (node (lf 120956816408724) (lf 1080947480969297944) (lf 8560262135479863541828) (lf 120956816408724)) (node (lf 15235342531) (lf 1080958476085968940) (lf 15235342531) (lf 15235342531)) (node (lf 8121032807) (lf 1130522262853320712) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 6124985642184786214924) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 835595) (lf 855765297221861396) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8855256896282189807644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 8855392018564662329398) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 1130512369127571492) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 963875879145439243) (lf 855768595756744730) (lf 2214731789)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621101266) (lf 105559962107968) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326223) (lf 999917872384557144) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 8855139800492854706200) (lf 1071947978161913894) (lf 48930482233367)) (node (lf 4094124061) (lf 7822230229749414133804) (lf 4094124061) (lf 4094124061)) (node (lf 105784551419033653416149022) (lf 1117010363385954390) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 7305658325498614562824) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 7896161310237346398232) (lf 999917870841004112) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 7527136372163099492404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355929156955920744490) (lf 137998105182220) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441021) (lf 1044912086343401484) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548869) (lf 918817891967762443) (lf 972854491231813644) (lf 548869)) (node (lf 6644129827) (lf 1080947480969658392) (lf 6644129827) (lf 6644129827)) (node (lf 7047159877) (lf 8855392017465150701620) (lf 7047159877) (lf 7047159877)) (node (lf 16108085454) (lf 137999849668630) (lf 16108085454) (lf 16108085454))) (node (node (lf 1269899) (lf 98965106671668) (lf 747682203089190934) (lf 1269899)) (node (lf 95119165653132) (lf 9150539909450900865052) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223377) (lf 1080969471201902650) (lf 6510223377) (lf 6510223377)) (node (lf 136905775456473) (lf 1130514568553513002) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 116555346771979) (lf 882796790993436704) (lf 12013707411)) (node (lf 3691405335) (lf 123158187999296) (lf 3691405335) (lf 3691405335)) (node (lf 66526426865689) (lf 9150548943038434689100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 7231790284410349322248) (lf 3277089) (lf 3277089))) (node (node (lf 32437539397651) (lf 774702704831594520) (lf 999895880608383024) (lf 32437539397651)) (node (lf 105565935550622) (lf 7822284272944942678060) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095064) (lf 137998105485324) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 8781505937789120135176) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 864776899690758172) (lf 891789697402585100) (lf 1335431)) (node (lf 11611185315) (lf 6641602571436743295004) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 918834384642457654) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13577312604388730732592) (lf 1130507970409906202) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6346382602072256233604) (lf 864791193341919286) (lf 972868784883023894) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 100067101294636) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 136347495645242) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014103650366) (lf 1130511271360757822) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 123154631229530) (lf 118753162035232) (lf 117110136283283)) (node (lf 4362526773) (lf 14227914836) (lf 4362526773) (lf 4362526773)) (node (lf 1008925627905638552) (lf 963886874530332756) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326251) (lf 999873890375352328) (lf 3326251) (lf 3326251))) (node (node (lf 33537319477275) (lf 7822239225953552613400) (lf 8191327250706466537534) (lf 33537319477275)) (node (lf 1581232) (lf 8855392013067104190508) (lf 1581232) (lf 1581232)) (node (lf 61029942616135) (lf 137997836271624) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 999873890375827464) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 12886007872) (lf 6051225691885624573972) (lf 4630618117)) (node (lf 95668720124038) (lf 810733701679185948) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124496039062568972) (lf 9150449851752004452406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056439) (lf 138002265882656) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 6040272907) (lf 999907975236206614) (lf 1302667)) (node (lf 132504104607919) (lf 116560312827956) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 7896161332227578953792) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 1130525565549002822) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957885309060) (lf 1117024658312331376) (lf 8560145025396877279270) (lf 7822230220957885309060)) (node (lf 33539064422427) (lf 15033253984) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304989) (lf 1117009263874326612) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 999873890375434248) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 7896071238244798824472) (lf 999907975236288582) (lf 1302559)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 61030211084387) (lf 1130484879725854732) (lf 61030211084387) (lf 61030211084387)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 1138794) (lf 972858889278324756) (lf 1368199)) (node (lf 95668988559498) (lf 85767947239452) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 963870382661222454) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1008911876090232843) (lf 972862187813208090) (lf 3288473609)) (node (lf 12148170915) (lf 12214681654) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 9150593972437638709312) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 5460866824533992112136) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 100065759117336) (lf 7969849217236121141290) (lf 18143619751945)) (node (lf 4094074925) (lf 810742497772208172) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926440472734) (lf 1080987063388209242) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178833) (lf 8560036922513145774088) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732825) (lf 954846691000483864) (lf 1071978764487606352) (lf 35736342732825)) (node (lf 117661100425350) (lf 8265006135112823734324) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315742765) (lf 1130488178797658132) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 7010456379322219577356) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548875) (lf 83568923705355) (lf 7010528436916257636364) (lf 548875)) (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 5973352457) (lf 963869283149594676) (lf 5973352457) (lf 5973352457)) (node (lf 131957436039342) (lf 138001460477974) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 24740152582149) (lf 954862082686615563) (lf 107756703186966) (lf 24740152582149)) (node (lf 3288719399) (lf 85768752807964) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1117004865827602490) (lf 6107603027) (lf 6107603027)) (node (lf 16712007896) (lf 1130525563669954602) (lf 16712007896) (lf 16712007896))) (node (node (lf 945853788618653843) (lf 117653784674315) (lf 96762392346656) (lf 945853788618653843)) (node (lf 7986405399) (lf 136352327729216) (lf 7986405399) (lf 7986405399)) (node (lf 8120901657) (lf 1080976068271882316) (lf 8120901657) (lf 8120901657)) (node (lf 3195173) (lf 7969660047360073564168) (lf 3195173) (lf 3195173))) (node (node (lf 50031738707987) (lf 9150359763266782461976) (lf 8781695110963702595632) (lf 50031738707987)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 137999716098084) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 85767946993675) (lf 8781559983183671934988) (lf 1597579)) (node (lf 11611185285) (lf 7822194192156302082076) (lf 11611185285) (lf 11611185285)) (node (lf 927853687049044106) (lf 1008906378532044854) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175186096) (lf 137999044706330) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046286980775231620) (lf 100061598367755) (lf 891817184522125334) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 7114375226) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 138001460625470) (lf 3227907) (lf 3227907))) (node (node (lf 99516071190661) (lf 131948912263175) (lf 1044957166320730144) (lf 99516071190661)) (node (lf 8120705079) (lf 14362034262) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454554264) (lf 8855401042256591503444) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 6125012661583527231496) (lf 3309873) (lf 3309873))) (node (node (lf 10478020867438799962124) (lf 819738701910687768) (lf 7969885260326791331908) (lf 10478020867438799962124)) (node (lf 5570650179) (lf 8855401020266358947884) (lf 5570650179) (lf 5570650179)) (node (lf 65428391780391) (lf 1130494775062216712) (lf 65428391780391) (lf 65428391780391)) (node (lf 3506539) (lf 8560262102494514708488) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221568645) (lf 14228217940) (lf 7231817312605183361044) (lf 13221568645)) (node (lf 1400875) (lf 819740897981153308) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 918834386387435574) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056419) (lf 127551201411104) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 7114014731) (lf 130849266335766) (lf 1433735)) (node (lf 132504104607889) (lf 12080431156) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 8855392024062220468288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 1130525565817438282) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 6715317487938654404632) (lf 7969876236634862157862) (lf 84023517546408279848181766)) (node (lf 32439015923739) (lf 16107044966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927826794610844) (lf 117654858448982) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211591) (lf 7305649318299359805448) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 8560262136579375169606) (lf 6375612447)) (node (lf 14295802051) (lf 8264961099116549947444) (lf 14295802051) (lf 14295802051)) (node (lf 59930564976683) (lf 1130493675819008012) (lf 59930564976683) (lf 59930564976683)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 16107266160) (lf 8191120062033862934548) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1116978477548388380) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 100062672404534) (lf 13893198023) (lf 13893198023)) (node (lf 974935) (lf 1130507971215212582) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 1080969471201902603) (lf 765696604417376282) (lf 5436219409)) (node (lf 819754100241744018) (lf 14227767354) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 1080969471202246720) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195163) (lf 6124949611188743929864) (lf 3195163) (lf 3195163))) (node (node (lf 2214797321) (lf 116558433779736) (lf 891806190077001770) (lf 2214797321)) (node (lf 35738356244535) (lf 819749694074175532) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609909481630) (lf 136347495743578) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424597) (lf 765686708812726280) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 8265105198911463276568) (lf 8781695136252470034526) (lf 53330676293657)) (node (lf 5973270597) (lf 7822338320538517733428) (lf 5973270597) (lf 5973270597)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 693631313797922828) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080947482513244184) (lf 765688907835981836) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535097922191368) (lf 1080962874132348980) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 62129856913489) (lf 16844980246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 98962086723595) (lf 765702099425329174) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1008892085283848220) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 2048220) (lf 1130507971886301232) (lf 2048220) (lf 2048220))) (node (node (lf 46732801155093) (lf 1008923973604081750) (lf 104458973855776) (lf 46732801155093)) (node (lf 65425170161703) (lf 123158993305676) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930391) (lf 8855446073854818779212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227943) (lf 747672307484508168) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 7822230218754297856024) (lf 8781532989073698357310) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 8265060173910305767468) (lf 4362592289) (lf 4362592289)) (node (lf 15638225061) (lf 138001863581764) (lf 15638225061) (lf 15638225061)) (node (lf 3440993) (lf 891787498379329544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 12080701492) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 774704904928591900) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1130534358689366042) (lf 958547) (lf 958547))) (node (node (lf 385055) (lf 100064887128118) (lf 1071961172301299734) (lf 385055)) (node (lf 1450033) (lf 11543560236) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 136347495776314) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3318163) (lf 1130531062570352702) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 123152416636939) (lf 891802891542118436) (lf 117108525670533)) (node (lf 8120606745) (lf 131955757547606) (lf 8120606745) (lf 8120606745)) (node (lf 50033349713947) (lf 1080980466318393428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227961) (lf 8781343808202534502408) (lf 3227961) (lf 3227961))) (node (node (lf 121506572230805) (lf 918817891968040984) (lf 972885277557784644) (lf 121506572230805)) (node (lf 14161584323) (lf 94565114265644) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118569510) (lf 1130511267736879112) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408241) (lf 666609712141336588) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074183301) (lf 1138778) (lf 8781343814799604269076) (lf 11074183301)) (node (lf 58827831894059) (lf 819740900128636956) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960037978252) (lf 954863182601158710) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 1130496975964553252) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 136348770959418) (lf 1044957166320730134) (lf 1695919)) (node (lf 1080969475564880016) (lf 12214288438) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881991) (lf 963875880219361344) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211535) (lf 122053643190352) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 7895909108658213191704) (lf 8781559997477323096102) (lf 13745439023113)) (node (lf 11584825526706189451290) (lf 136355548954736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 1008923971389489238) (lf 6510338135) (lf 6510338135)) (node (lf 3408201) (lf 8781388844198808289288) (lf 3408201) (lf 3408201))) (node (node (lf 4228112407) (lf 918817893713018904) (lf 999910174259544138) (lf 4228112407)) (node (lf 14295801989) (lf 1008905279020417076) (lf 14295801989) (lf 14295801989)) (node (lf 58830516477995) (lf 1130507969470382092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 765688905285681164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 83572078723204) (lf 16644137080) (lf 891794095449096212) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 8265006121918684200988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714439) (lf 9150593966940080570422) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 137999850012710) (lf 7986667575) (lf 7986667575))) (node (node (lf 96766755176584) (lf 112159515000908) (lf 7969849208440028119066) (lf 96766755176584)) (node (lf 99517816152213) (lf 835642) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 954875278034370636) (lf 8120901719) (lf 8120901719)) (node (lf 3375389) (lf 7453115184498247565320) (lf 3375389) (lf 3375389))) (node (node (lf 119307280490633) (lf 10201382936) (lf 8560262121186212380714) (lf 119307280490633)) (node (lf 4362592311) (lf 8855256905078282829868) (lf 4362592311) (lf 4362592311)) (node (lf 53332689952801) (lf 1080987063388258400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 7305703361494888349704) (lf 3359063) (lf 3359063))) (node (node (lf 87046201075363972919820304) (lf 1008889885857890328) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094343) (lf 918833287144243252) (lf 7047094343) (lf 7047094343)) (node (lf 62129856929839) (lf 1130512368053829652) (lf 62129856929839) (lf 62129856929839)) (node (lf 702645106632753163) (lf 738667307118886924) (lf 702645106632753163) (lf 702645106632753163)))))) (node (node (node (node (node (lf 90117) (lf 819738704125280280) (lf 891789696731185164) (lf 90117)) (node (lf 2885984291) (lf 8855446045267516456984) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 8265096207105371308084) (lf 5973352517) (lf 5973352517)) (node (lf 7449960527) (lf 137999044263958) (lf 7449960527) (lf 7449960527))) (node (node (lf 352267) (lf 864785695783780396) (lf 8560262109091584475156) (lf 352267)) (node (lf 792728653582860428) (lf 9150503880653881835548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 105559156588602) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 1130507971483648042) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 963886877818667092) (lf 747687700647411744) (lf 3422773267)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 8265105227498765598796) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 666607513118081032) (lf 3178785) (lf 3178785))) (node (node (lf 14496768136) (lf 7527046284777389129752) (lf 882802289357127728) (lf 14496768136)) (node (lf 106115691372703) (lf 94565114003500) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401054597152) (lf 136347495776358) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 7969849198544423469064) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597573) (lf 819740897712504843) (lf 8560145011103226118156) (lf 1597573)) (node (lf 1315079680977813508) (lf 10469851164) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 58829979607107) (lf 1116991671688282164) (lf 58829979607107) (lf 58829979607107)) (node (lf 13577312605488510992432) (lf 1130494776270176282) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112710479093893) (lf 100059450884107) (lf 891803990382395414) (lf 112710479093893)) (node (lf 11879702699) (lf 1116978477548781596) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 6845841466) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 210014640652382) (lf 1130522265537675312) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108257235091) (lf 1117010364392734806) (lf 107757508788256) (lf 117108257235091)) (node (lf 135252212596902) (lf 117661971955796) (lf 135252212596902) (lf 135252212596902)) (node (lf 136903762026649) (lf 1080976068272013388) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244331) (lf 909801896485765128) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 8855247886883911794712) (lf 7969903271426765963326) (lf 1286173)) (node (lf 12953567408) (lf 954857685043019820) (lf 12953567408) (lf 12953567408)) (node (lf 127558517031076) (lf 138004682154094) (lf 127558517031076) (lf 127558517031076)) (node (lf 3408231) (lf 909801896888844296) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 12214951990) (lf 891794094777614356) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7822230220953321111580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 864791190858891318) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 138001460477984) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 112159514787898) (lf 1071964470836232214) (lf 1302673)) (node (lf 11216124835161333678096) (lf 12080070708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 918839884214009920) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309074) (lf 136348770959462) (lf 7305766428382346068006) (lf 7822230220957885309074)) (node (lf 1405189058732654616) (lf 16107044954) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 12765570287405265141786) (lf 9150593983432754987092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3506491) (lf 909801896485847048) (lf 3506491) (lf 3506491))) (node (node (lf 120956816408716) (lf 1116976278525132824) (lf 8781623064364780814404) (lf 120956816408716)) (node (lf 14161633475) (lf 1116987273641803820) (lf 14161633475) (lf 14161633475)) (node (lf 8121098345) (lf 1130525561388253192) (lf 8121098345) (lf 8121098345)) (node (lf 3391859) (lf 6272559594774731063308) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 1138790) (lf 882786895388737556) (lf 319495)) (node (lf 783720904639398026) (lf 864776894657544220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 1130514568150859812) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 105559156588555) (lf 882790193923620890) (lf 3288473613)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 105560230543424) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 1130534362850115672) (lf 3162391) (lf 3162391))) (node (node (lf 1677910025) (lf 9150287705672744402968) (lf 8191327237512327004198) (lf 1677910025)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 123710025162959) (lf 1117010363385987158) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391821) (lf 7453232278088559411208) (lf 3391821) (lf 3391821))) (node (node (lf 14966841503) (lf 954846689926742040) (lf 1044953867785797712) (lf 14966841503)) (node (lf 118211393151171) (lf 7822284277342989189172) (lf 118211393151171) (lf 118211393151171)) (node (lf 13355938164155175485482) (lf 1130525561656688652) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473789) (lf 6051225687487578062860) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548871) (lf 954846692946640920) (lf 7231871351402665394188) (lf 548871)) (node (lf 11208532131) (lf 1080947480969691160) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 9150539922645040398388) (lf 5973254153) (lf 5973254153)) (node (lf 16108085422) (lf 138000118136854) (lf 16108085422) (lf 16108085422))) (node (node (lf 1400971) (lf 98965375107124) (lf 855768595756695574) (lf 1400971)) (node (lf 96768634421388) (lf 963856088204754972) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965201) (lf 1116998268757737530) (lf 7583965201) (lf 7583965201)) (node (lf 16712122600) (lf 138000118448170) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 91264834125856) (lf 14161191059)) (node (lf 4228309031) (lf 12885737536) (lf 4228309031) (lf 4228309031)) (node (lf 8120967257) (lf 1008918473160212556) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 7305577260705321746440) (lf 3293473) (lf 3293473))) (node (node (lf 50029725442067) (lf 774702705636900888) (lf 8191327243009885143088) (lf 50029725442067)) (node (lf 105565935485086) (lf 8265006130714777223212) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101313244) (lf 16845283350) (lf 15101313244) (lf 15101313244)) (node (lf 3490139) (lf 7305793433487435923464) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 918820090991050759) (lf 8560181039900245147660) (lf 1597575)) (node (lf 12148056227) (lf 6715389547731715719196) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 954863182198292534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192074417) (lf 1130511268944838682) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7526974222789667537028) (lf 918834388870463542) (lf 999890383049900054) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 11543199788) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 123152148201530) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 891817187676307518) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657349) (lf 9328967770) (lf 122052099571744) (lf 86321931657349)) (node (lf 3691421721) (lf 14227947604) (lf 3691421721) (lf 3691421721)) (node (lf 9150593986187843240088) (lf 8265105231896812109908) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3457325) (lf 1044909887320145928) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 7896026202248525037592) (lf 8560262132181328658494) (lf 15944730714125)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130488177992351752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 1044909887320621064) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9463472261) (lf 12885426187) (lf 6125012668180596998164) (lf 9463472261)) (node (lf 100066766635142) (lf 810733701947621404) (lf 100066766635142) (lf 100066766635142)) (node (lf 12249124497688531337228) (lf 7896125297933001785398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023651) (lf 7852392480) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 9328869434) (lf 111056043720726) (lf 1433739)) (node (lf 106114751766673) (lf 117659824472116) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 954868680159297600) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 1130534361642156102) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 85772107743256) (lf 8781505954281794551846) (lf 47832447000599)) (node (lf 34638576115755) (lf 131956428636256) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1080980466318524500) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1044909887320227848) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 864774697379168280) (lf 1044943972181082182) (lf 2214846491)) (node (lf 5704884293) (lf 7822239241346715402292) (lf 5704884293) (lf 5704884293)) (node (lf 61030211084363) (lf 137998104707084) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 7305577262904345001996) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 16107044871) (lf 999880487445200916) (lf 1630343)) (node (lf 1417261) (lf 1008892084880883740) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8855401025763917086774) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 105562176798784) (lf 7231871359099246788634) (lf 5435957257)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 105560230641728) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 630578716099051528) (lf 3293463) (lf 3293463))) (node (node (lf 2214797333) (lf 10201022488) (lf 8191210146121038413866) (lf 2214797333)) (node (lf 4094074909) (lf 810742498040643628) (lf 4094074909) (lf 4094074909)) (node (lf 123160269340830) (lf 1117015860944044122) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342673) (lf 8781397851398063046664) (lf 3342673) (lf 3342673))) (node (node (lf 53328528777241) (lf 8855392002071987912728) (lf 1071984262045827152) (lf 53328528777241)) (node (lf 117661570228358) (lf 864790091347263540) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584194637) (lf 137998641659924) (lf 7584194637) (lf 7584194637)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 1008889888475185176) (lf 7231889365801174908940) (lf 286739)) (node (lf 11476983971) (lf 10469457948) (lf 11476983971) (lf 11476983971)) (node (lf 7047094281) (lf 8855401024664405458996) (lf 7047094281) (lf 7047094281)) (node (lf 16040706222) (lf 138001863180310) (lf 16040706222) (lf 16040706222))) (node (node (lf 42334217805837) (lf 963869285364187188) (lf 5368971286) (lf 42334217805837)) (node (lf 4228259887) (lf 85769021243420) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 116554273030202) (lf 6107619411) (lf 6107619411)) (node (lf 892989) (lf 1130531061228175402) (lf 892989) (lf 892989))) (node (node (lf 1220629) (lf 117657073041494) (lf 972874282441244704) (lf 1220629)) (node (lf 34638307680295) (lf 116561923440716) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 1117004865827717196) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 8191020976244990836744) (lf 3309861) (lf 3309861))) (node (node (lf 85231410240267290920763402) (lf 6715425574329711493144) (lf 7305793463174249873470) (lf 85231410240267290920763402)) (node (lf 4362592317) (lf 7822338316140471222316) (lf 4362592317) (lf 4362592317)) (node (lf 1859779) (lf 138000118751274) (lf 1859779) (lf 1859779)) (node (lf 3342687) (lf 8191237149027105013768) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 1044912086343876620) (lf 1335443)) (node (lf 12148056197) (lf 7895981168451274506268) (lf 12148056197) (lf 12148056197)) (node (lf 113263389532298) (lf 100062403706934) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507124957360) (lf 1130522264061280282) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 253969) (lf 100064886997046) (lf 972881979022753814) (lf 253969)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 131948912361530) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 1130522266477199422) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235077) (lf 136348502523994) (lf 7305658340891777351716) (lf 117108257235077)) (node (lf 8120623129) (lf 123159664394326) (lf 8120623129) (lf 8120623129)) (node (lf 52232909905995) (lf 9150548947436481200212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391797) (lf 6272586614173472079880) (lf 3391797) (lf 3391797))) (node (node (lf 10478020865789331144716) (lf 819738702179123224) (lf 8191246189211708604484) (lf 10478020865789331144716)) (node (lf 6644392003) (lf 9150548925446248644652) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 1130496974085505032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539307) (lf 8781623031379431981064) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 7305604288900155785236) (lf 10000375941)) (node (lf 32438747504683) (lf 7084369465202851627036) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713499443340) (lf 918834386655871030) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056403) (lf 138004279394336) (lf 2056403) (lf 2056403))) (node (node (lf 1695879) (lf 9329000506) (lf 999917870841004054) (lf 1695879)) (node (lf 864788446912544912) (lf 12080463924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 9150539929242110165056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 1130531063375659082) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 702645108646051864) (lf 7453376409769309945894) (lf 84023517546408279781031942)) (node (lf 11584834534455804051498) (lf 16643981414) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1826911) (lf 1080981565830021206) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7453223270889304653832) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 7896125281440327368728) (lf 8781623065464292442182) (lf 2080595991)) (node (lf 14295867589) (lf 819754095073476660) (lf 14295867589) (lf 14295867589)) (node (lf 61030076801099) (lf 1130494775330652172) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473785) (lf 8191020978444014092300) (lf 3473785) (lf 3473785)))) (node (node (node (lf 684626317392527492) (lf 16643981319) (lf 7305793440084505690132) (lf 684626317392527492)) (node (lf 59926672416811) (lf 7527136358968959959068) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 1080963973643976758) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 1130511269750145062) (lf 974903) (lf 974903))) (node (node (lf 9731940489) (lf 963882476215304203) (lf 8191120065332397817882) (lf 9731940489)) (node (lf 1482805) (lf 14362001466) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1116998268758081600) (lf 6510288983) (lf 6510288983)) (node (lf 3244315) (lf 6272523563778688778248) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 117657945423896) (lf 1044928579018293290) (lf 48930482233353)) (node (lf 35738356244527) (lf 7084369473998944649260) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 131948912394330) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 8560054936911655288840) (lf 3473749) (lf 3473749))) (node (node (lf 87045020344130017658339344) (lf 963853889986805784) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047012421) (lf 7896125296833490157620) (lf 7047012421) (lf 7047012421)) (node (lf 62129856929895) (lf 1130500273425743892) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506559) (lf 7969687071156861091852) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 8191120057635816423436) (lf 1106053)) (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1116991671688183860) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 138003608223766) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293082253) (lf 98965375500340) (lf 909817289648668694) (lf 95118293082253)) (node (lf 7449468971) (lf 85769021341724) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 117653784674362) (lf 14430134467) (lf 14430134467)) (node (lf 7986864223) (lf 1130512369932877872) (lf 7986864223) (lf 7986864223))) (node (node (lf 29139004465157) (lf 117656804704342) (lf 972881979022753824) (lf 29139004465157)) (node (lf 65425170161687) (lf 13691043916) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622509721) (lf 9150593979034708475980) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260711) (lf 765686706262425608) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 7896017195049270280216) (lf 891817185193279550) (lf 711654513434574986)) (node (lf 35738356162593) (lf 918828889097732140) (lf 35738356162593) (lf 35738356162593)) (node (lf 15235326117) (lf 138001997799494) (lf 15235326117) (lf 15235326117)) (node (lf 3473761) (lf 7969885227341442498568) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 12080021515) (lf 8560289126291302236172) (lf 1089541)) (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 7822284278442500816950) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 137999715434528) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 1116992772206690358) (lf 891820483057057814) (lf 647215)) (node (lf 62126769446957) (lf 11543593004) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217428) (lf 7822338327135587500096) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3350935) (lf 1130534361105285182) (lf 3350935) (lf 3350935))) (node (node (lf 117110136348821) (lf 1117015860944044043) (lf 7969885242734605287460) (lf 117110136348821)) (node (lf 8120705049) (lf 136353804124246) (lf 8120705049) (lf 8120705049)) (node (lf 1558297154224275530) (lf 1117009263874228308) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277113) (lf 747672307484590088) (lf 3277113) (lf 3277113))) (node (node (lf 121506572230797) (lf 954846689523875864) (lf 999906875724660804) (lf 121506572230797)) (node (lf 15235326147) (lf 1116987273641672748) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 1130512367248523272) (lf 1908841) (lf 1908841)) (node (lf 3457393) (lf 5682263784414951669772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 738671705165398036) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 918839882200645643) (lf 738675003700281370) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 105565330604086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653084887) (lf 963875880487796800) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244303) (lf 138003608223824) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 702645110793535512) (lf 972868784883367974) (lf 1677910037)) (node (lf 4362575931) (lf 810742494819418156) (lf 4362575931) (lf 4362575931)) (node (lf 6376087639) (lf 8855446079352376918102) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 6272640657369000624136) (lf 3457353) (lf 3457353))) (node (node (lf 6375596055) (lf 918817893981454360) (lf 1044946171204337738) (lf 6375596055)) (node (lf 954875284410613892) (lf 98963160514612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355938164705535475786) (lf 1130511268005314572) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375485) (lf 882782497342144524) (lf 3375485) (lf 3375485)))) (node (node (node (lf 83572548509830) (lf 810742500255236140) (lf 7969885233938512265236) (lf 83572548509830)) (node (lf 97318390292645) (lf 864776897476165660) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 100062672502838) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 1130522264866586662) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 112159515033676) (lf 1044919782925271066) (lf 1204243)) (node (lf 12148162724) (lf 868410) (lf 12148162724) (lf 12148162724)) (node (lf 5973401625) (lf 954875278302806092) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 630578719991365640) (lf 3391773) (lf 3391773))) (node (node (lf 10268868744) (lf 10201415704) (lf 855780691592855600) (lf 10268868744)) (node (lf 4228341815) (lf 864785690750566444) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 1117015860944093280) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408215) (lf 792708306576998408) (lf 3408215) (lf 3408215))) (node (node (lf 87046201075363972919787536) (lf 83569729552408) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436399625) (lf 8855355988668131672116) (lf 5436399625) (lf 5436399625)) (node (lf 7584211047) (lf 1130514567077117972) (lf 7584211047) (lf 7584211047)) (node (lf 10201653272) (lf 747674506507845644) (lf 10201653272) (lf 10201653272)))))) (node (node (node (node (node (lf 155653) (lf 864774700399067160) (lf 909804095509102604) (lf 155653)) (node (lf 2886000675) (lf 9150593950447406153752) (lf 2886000675) (lf 2886000675)) (node (lf 7047094341) (lf 954862083894837300) (lf 7047094341) (lf 7047094341)) (node (lf 7449960495) (lf 16844587030) (lf 7449960495) (lf 7449960495))) (node (node (lf 614411) (lf 94567328989228) (lf 8560289130689348747284) (lf 614411)) (node (lf 96768634470564) (lf 954848889755303964) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192781) (lf 1008911876090232890) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147481) (lf 1130511270018580522) (lf 8121147481) (lf 8121147481))) (node (node (lf 5570256915) (lf 116554273030155) (lf 765703198936973344) (lf 5570256915)) (node (lf 4228309043) (lf 117660629778496) (lf 4228309043) (lf 4228309043)) (node (lf 8120901717) (lf 963882477289128012) (lf 8120901717) (lf 8120901717)) (node (lf 3211553) (lf 5682263782215928414216) (lf 3211553) (lf 3211553))) (node (node (lf 118757524668552) (lf 7822194189957278826520) (lf 891809488611885104) (lf 118757524668552)) (node (lf 864796144030826654) (lf 1116987273641410604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212121) (lf 1117024657037197414) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 8191210127429340741640) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 864776894657298439) (lf 882782498147827724) (lf 1138823)) (node (lf 1315079681447600132) (lf 131951865233436) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99739700883462732043010058) (lf 1116991671688314932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577312605488510795824) (lf 1130496975293464602) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835717) (lf 100064886734902) (lf 909818389160312854) (lf 112711552835717)) (node (lf 11879702695) (lf 9150666010240467468316) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 7114276922) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 210014640652350) (lf 1130525564072607792) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516339626131) (lf 1117010364661170262) (lf 108857020432416) (lf 99516339626131)) (node (lf 135252682399910) (lf 14227816532) (lf 135252682399910) (lf 135252682399910)) (node (lf 136904298930329) (lf 1117004865827848268) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260715) (lf 74772159578120) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 9150395792063801491480) (lf 972881979022901310) (lf 18143888236565)) (node (lf 1581246) (lf 8265096202707324796972) (lf 1581246) (lf 1581246)) (node (lf 15168209060) (lf 1130480481410842632) (lf 15168209060) (lf 15168209060)) (node (lf 3424615) (lf 7969903241739952013320) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 475147) (lf 81369229344788) (lf 1409392645)) (node (lf 100617059360931) (lf 810733700873879580) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 864791191127326774) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 138001863180320) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 116553870163979) (lf 108857020432406) (lf 1433745)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 8855355995265201438784) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 1130514570432561222) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 131950724382826) (lf 7969849215037097885734) (lf 7822230218758660702340)) (node (lf 34638710399019) (lf 16643981402) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 116555346919508) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 74772159660040) (lf 3522875) (lf 3522875))) (node (node (lf 990878240020267148) (lf 7527136356769936703512) (lf 8781560015069509140550) (lf 990878240020267148)) (node (lf 15235375299) (lf 9150666019036560490540) (lf 15235375299) (lf 15235375299)) (node (lf 16712081641) (lf 1130531058946473992) (lf 16712081641) (lf 16712081641)) (node (lf 3424627) (lf 6493920523659648335884) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 868359) (lf 891794094777696276) (lf 581639)) (node (lf 95669055742090) (lf 918820090991296540) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 963870381855916086) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 137999715794980) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 105562445135936) (lf 891797393312579610) (lf 5435957261)) (node (lf 3959840787) (lf 123157516910646) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568621101254) (lf 1080969471202115648) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3211543) (lf 1130534363252768862) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 94568200896536) (lf 8560289140584953397286) (lf 48929945346057)) (node (lf 4362575917) (lf 810742496966901804) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162911) (lf 123152148201562) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457357) (lf 747672310303211528) (lf 3457357) (lf 3457357))) (node (node (lf 122058542669978) (lf 8265096191712208519192) (lf 1071975465952673872) (lf 122058542669978)) (node (lf 963883583311200390) (lf 7896071253637961613364) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194667) (lf 1130534357749841932) (lf 7584194667) (lf 7584194667)) (node (lf 3506557) (lf 6125012663782550487052) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 954846689523597323) (lf 7453232280287582666764) (lf 155659)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 7046995977) (lf 963869282344288308) (lf 7046995977) (lf 7046995977)) (node (lf 131957436039342) (lf 138000520839190) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1663115) (lf 864790088797028363) (lf 91262015504406) (lf 1663115)) (node (lf 1433647) (lf 963856089010061340) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 112156226453562) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712122584) (lf 972870985852846122) (lf 16712122584) (lf 16712122584))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 855777391849848864) (lf 12013756563)) (node (lf 4228309015) (lf 12885770304) (lf 4228309015) (lf 4228309015)) (node (lf 6510288921) (lf 112157031874636) (lf 6510288921) (lf 6510288921)) (node (lf 3326241) (lf 7453151213295266594824) (lf 3326241) (lf 3326241))) (node (node (lf 50031738724379) (lf 774702705905336344) (lf 8560262124484747264048) (lf 50031738724379)) (node (lf 864796144030826654) (lf 864785693300752428) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101313240) (lf 137999045009434) (lf 15101313240) (lf 15101313240)) (node (lf 3539291) (lf 7453367386077380771848) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 918820090991050763) (lf 909804095912099852) (lf 1204363)) (node (lf 99517413499013) (lf 774704901707366428) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455107) (lf 963870381587251254) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175186152) (lf 1130512368456482842) (lf 16175186152) (lf 16175186152))) (node (node (lf 7527046280383705464964) (lf 954863185621057590) (lf 1044926379994693654) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785989) (lf 123152416636986) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 1130512370872401982) (lf 3195139) (lf 3195139))) (node (node (lf 99516339658901) (lf 7114276871) (lf 127550328799264) (lf 99516339658901)) (node (lf 8120623157) (lf 131955623329876) (lf 8120623157) (lf 8120623157)) (node (lf 1117012018962530456) (lf 963886875335639124) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3178801) (lf 1071931485487022088) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 819738701105381400) (lf 8781623061066245931070) (lf 18143888187405)) (node (lf 5033730115) (lf 963864884297777196) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 137997836353544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 1071931485487497224) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 6272586620770541846548) (lf 10000343173)) (node (lf 100067236438150) (lf 8855247889082935050268) (lf 100067236438150) (lf 100067236438150)) (node (lf 112713566560397) (lf 918834385582129206) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 16844980256) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 123151745236999) (lf 118753162035222) (lf 1695883)) (node (lf 132504104607917) (lf 12080332852) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907527) (lf 8265096213702441074752) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 138002265931850) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 6346382606463792283672) (lf 7305793449980110340134) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1117009263874359380) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1071931485487104008) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 8855301930079440338968) (lf 1071965570347958342) (lf 2214846487)) (node (lf 117111747289283) (lf 7896026217641687826484) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030211084331) (lf 1130488178260787212) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408249) (lf 7453151215494289850380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1071938082556870676) (lf 1122313)) (node (lf 26941055131685) (lf 85769020981276) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1008906378532306998) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1130500274633703462) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 105560230330379) (lf 7453232287984164061210) (lf 3288604689)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1080969471202213952) (lf 5973401685) (lf 5973401685)) (node (lf 3326231) (lf 5682227753418909384712) (lf 3326231) (lf 3326231))) (node (node (lf 1677893641) (lf 105563317338136) (lf 8560145027595900534826) (lf 1677893641)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 123160269275294) (lf 7114375258) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 6494019600652427411464) (lf 3375445) (lf 3375445))) (node (node (lf 53328528777233) (lf 9150539907251877609496) (lf 8560289168072744091736) (lf 53328528777233)) (node (lf 963883583311200390) (lf 864790091615698996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584194605) (lf 1130493676355878932) (lf 7584194605) (lf 7584194605)) (node (lf 3408255) (lf 7305604284502109274124) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 1008889885857349643) (lf 7305676342096147333132) (lf 548883)) (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 7047159817) (lf 98962892341300) (lf 7047159817) (lf 7047159817)) (node (lf 1974385) (lf 138001997414422) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 963869282075574283) (lf 118753161642006) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1080949679992815644) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1008922871206674490) (lf 14430150867) (lf 14430150867)) (node (lf 208914994790460) (lf 1130534359763107882) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 29139004497941) (lf 1008923973335646294) (lf 882809985133166624) (lf 29139004497941)) (node (lf 34638307680279) (lf 117661435084876) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762043093) (lf 1008918473562914892) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 693629111150755848) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 810731499703140376) (lf 882809985938522174) (lf 85232590831888008332066826)) (node (lf 35738356260913) (lf 7896125292435443646508) (lf 35738356260913) (lf 35738356260913)) (node (lf 1859747) (lf 138000521404464) (lf 1859747) (lf 1859747)) (node (lf 3375457) (lf 8560172030501967134728) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1071933684510752780) (lf 1597587)) (node (lf 810742502000967812) (lf 774704903854850076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112163810721930) (lf 100062672142390) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175136944) (lf 1130525562596212762) (lf 16175136944) (lf 16175136944))) (node (node (lf 385041) (lf 1008906381149601846) (lf 999903577189629974) (lf 385041)) (node (lf 16040583343) (lf 11543461932) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 136347495743546) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675))) (node (node (lf 117110136316053) (lf 123154362843232) (lf 747687703466000420) (lf 117110136316053)) (node (lf 4362510361) (lf 14362132566) (lf 4362510361) (lf 4362510361)) (node (lf 52232909905947) (lf 1008922871206723668) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522869) (lf 693629114774667272) (lf 3522869) (lf 3522869))) (node (node (lf 10478020867438799912972) (lf 8855256894083166552088) (lf 8560181070686570725444) (lf 10478020867438799912972)) (node (lf 13356277955) (lf 1008900880974168108) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1130500272620437512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 8560289124092278980616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 14362435670) (lf 693635711844433940) (lf 11074117765)) (node (lf 58827026571307) (lf 7527091322972686172188) (lf 58827026571307) (lf 58827026571307)) (node (lf 120960038027404) (lf 8855355989767643299894) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056371) (lf 138004682096672) (lf 2056371) (lf 2056371))) (node (node (lf 1433759) (lf 131948912001035) (lf 1044953867785797654) (lf 1433759)) (node (lf 1080969475564880044) (lf 131953475846196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511405016791359471638) (lf 963875879414054976) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 1130534361910591562) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 891803991053746214) (lf 1253401)) (node (lf 11584834534455804051482) (lf 16107044970) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690034775) (lf 1117010363385856086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 738665111048454152) (lf 3260743) (lf 3260743))) (node (node (lf 4228112411) (lf 918817892907712536) (lf 8560289158177139441734) (lf 4228112411)) (node (lf 117111747289221) (lf 8855256909476329340980) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 1130496974353940492) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506553) (lf 8559955859918876213260) (lf 3506553) (lf 3506553)))) (node (node (node (lf 684626317392527492) (lf 16644104312) (lf 7453367392674450538516) (lf 684626317392527492)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1116992771199811638) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 1130512369261789222) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 112156226453515) (lf 8781415875692177211418) (lf 11879456909)) (node (lf 3557072917) (lf 737338) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 9150666030031676768320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 7231754255613330292744) (lf 3277083) (lf 3277083))) (node (node (lf 5972959257) (lf 10201284632) (lf 1071950177185169450) (lf 5972959257)) (node (lf 4362592315) (lf 7527091331768779194412) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 136347495776346) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490133) (lf 8781415865796572561416) (lf 3490133) (lf 3490133))) (node (node (lf 87046200935750735069642768) (lf 963853890255241240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294601) (lf 918833286070501428) (lf 4765294601) (lf 4765294601)) (node (lf 7584211051) (lf 1130507970007253012) (lf 7584211051) (lf 7584211051)) (node (lf 3539327) (lf 8191048000041778364428) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 8781415867995595816972) (lf 1138821)) (node (lf 1351717) (lf 10469720092) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1008905279423381556) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856716849) (lf 138004682096662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479126669) (lf 1116991672695062580) (lf 1071946878649925654) (lf 112710479126669)) (node (lf 4228243495) (lf 1080949679992913948) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 1008923970718318650) (lf 14430134419) (lf 14430134419)) (node (lf 7986864191) (lf 1130514568956166192) (lf 7986864191) (lf 7986864191))) (node (node (lf 46732801187861) (lf 117654589980683) (lf 999903577189629984) (lf 46732801187861)) (node (lf 104465887019174) (lf 13691076684) (lf 104465887019174) (lf 104465887019174)) (node (lf 136903762043033) (lf 112157300408396) (lf 136903762043033) (lf 136903762043033)) (node (lf 3309863) (lf 855758700152012808) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 810731501850624024) (lf 7969885257028256448574) (lf 86871888846986)) (node (lf 4362575921) (lf 8855355984270085161004) (lf 4362575921) (lf 4362575921)) (node (lf 15637979301) (lf 138002266234954) (lf 15637979301) (lf 15637979301)) (node (lf 3490145) (lf 8191246156226359771144) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 12080734260) (lf 8781695091172493295628) (lf 872488965)) (node (lf 10847144907794593103878) (lf 6715425576528734748700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162635) (lf 7896071254737473241142) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 137999849668640) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 105557411708939) (lf 909834881834975254) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 131952938975276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 972894631594852500) (lf 7896125303430559924288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3449251) (lf 1130512371275055172) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 1117015862219309152) (lf 972867685371740196) (lf 117110136283269)) (node (lf 1405158271735988248) (lf 15033172058) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1558297154224275482) (lf 1008922871609426004) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359035) (lf 855758700152094728) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 83568923983896) (lf 1044942872669454404) (lf 121506572181645)) (node (lf 13624729795) (lf 1008900881645305900) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1130514566271811592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3482023) (lf 666609712812425228) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 15033524320) (lf 747678904554356756) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 819740900933943324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 954863183406465078) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 1130507971080994852) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187857) (lf 918839886428602432) (lf 747682203089240090) (lf 1187857)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 9150548936441364922432) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 138004279394384) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 702645111598841880) (lf 999890383050244134) (lf 18143619768329)) (node (lf 4094124085) (lf 7084360466799689891884) (lf 4094124085) (lf 4094124085)) (node (lf 6376087583) (lf 9150593984532266614870) (lf 6376087583) (lf 6376087583)) (node (lf 3162443) (lf 7010510420318724866056) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 8855355973274968883224) (lf 1071967769371213898) (lf 6375858207)) (node (lf 1630279) (lf 1080962874132086836) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475754) (lf 1130512367516958732) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391869) (lf 909804095509020684) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 94567328596012) (lf 8191246162823429537812) (lf 1138699)) (node (lf 97318390292621) (lf 9150449837458353291292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 1080963973644075062) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 1130525563401519142) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1080976070084001868) (lf 8191327230915257237530) (lf 1543675923)) (node (lf 12148162708) (lf 16107044922) (lf 12148162708) (lf 12148162708)) (node (lf 66526426882073) (lf 8855392030659290234956) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440925) (lf 7969624018563054534664) (lf 3440925) (lf 3440925))) (node (node (lf 118757524668552) (lf 131951596797976) (lf 7969849220534656024624) (lf 118757524668552)) (node (lf 4228341807) (lf 954857684640153644) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315920) (lf 1117015860944126048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 7231979435594699227144) (lf 3424599) (lf 3424599))) (node (node (lf 87046201075363972785569808) (lf 83569997987864) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047159879) (lf 9150503893848021368884) (lf 7047159879) (lf 7047159879)) (node (lf 7584211023) (lf 137998642053140) (lf 7584211023) (lf 7584211023)) (node (lf 10200743947) (lf 765688905285763084) (lf 10200743947) (lf 10200743947)))))) (node (node (node (node (node (lf 286725) (lf 864774695634010123) (lf 76971182915596) (lf 286725)) (node (lf 3422904355) (lf 83569998086168) (lf 3422904355) (lf 3422904355)) (node (lf 5436383241) (lf 954862084163272756) (lf 5436383241) (lf 5436383241)) (node (lf 7449927727) (lf 137999715434518) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 84664543035414) (lf 1155211)) (node (lf 96768634470540) (lf 8855392004271011168284) (lf 96768634470540) (lf 96768634470540)) (node (lf 7584096337) (lf 105560230330426) (lf 7584096337) (lf 7584096337)) (node (lf 13872496543863466164312) (lf 1130512369530224682) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 855775192826560544) (lf 10403094675)) (node (lf 3691405351) (lf 12885639232) (lf 3691405351) (lf 3691405351)) (node (lf 5973385241) (lf 8855401037858544992332) (lf 5973385241) (lf 5973385241)) (node (lf 3244321) (lf 666607513789169672) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 7895981166252251250712) (lf 972874282441506864) (lf 1269787)) (node (lf 105565935550638) (lf 7527136367765052981292) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095064) (lf 1117024657037197418) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440987) (lf 8560145008904202862600) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 864776894657298443) (lf 7453376395475658784780) (lf 1204359)) (node (lf 99517413499043) (lf 136349911810076) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291179273090748661770) (lf 864791188308705334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577312605488242360368) (lf 1130500273828397082) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112711552966797) (lf 864791188308672523) (lf 91264834125846) (lf 112711552966797)) (node (lf 12819243183) (lf 98967589650476) (lf 12819243183) (lf 12819243183)) (node (lf 12544308434414017740820) (lf 131948912263226) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640521278) (lf 1130534360165761072) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108525670547) (lf 123151745499147) (lf 1044943972181000224) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 123159530176596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 9150666036628746534988) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309867) (lf 972852292208476168) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 7527091320773662916632) (lf 999903577189777470) (lf 18143888236557)) (node (lf 12953567408) (lf 954857686116761644) (lf 12953567408) (lf 12953567408)) (node (lf 15570862244) (lf 1130484879457419272) (lf 15570862244) (lf 15570862244)) (node (lf 3457383) (lf 972852292208951304) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 1138746) (lf 999880487445118996) (lf 2483134469)) (node (lf 819750800901554310) (lf 8264952078723155656732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 8855301946572114755638) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13651122103079349665842) (lf 138001997414432) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695889) (lf 117653516009483) (lf 972886377069330454) (lf 1695889)) (node (lf 132503030849709) (lf 112162266251316) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 9150503900445091135552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 138001997496390) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 136348770959466) (lf 8191210143922015158310) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 15033221216) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305037) (lf 1080980466318491732) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 972852292208558088) (lf 3244351) (lf 3244351))) (node (node (lf 120956816359564) (lf 7822284261949826400280) (lf 972886377069412422) (lf 120956816359564)) (node (lf 8338874188302428700867) (lf 7084369478396991160372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16644964585) (lf 1130534357481406472) (lf 16644964585) (lf 16644964585)) (node (lf 3506547) (lf 7010429357724455305228) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122439) (lf 1106026) (lf 81369229426708) (lf 1122439)) (node (lf 94569476931722) (lf 954848888547131420) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 8265105215404137693238) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 1130525563267301412) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1008911876090232839) (lf 84667764310042) (lf 2214731785)) (node (lf 12282405043) (lf 12214648886) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 1116998268757950528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227927) (lf 1130534363923857512) (lf 3227927) (lf 3227927))) (node (node (lf 5972893719) (lf 98966247473176) (lf 855777393057972266) (lf 5972893719)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340878) (lf 123152416637018) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490125) (lf 7969741112153366380552) (lf 3490125) (lf 3490125))) (node (node (lf 53328528793629) (lf 954846690732048408) (lf 1044957166320730192) (lf 53328528793629)) (node (lf 113263053914246) (lf 864790090541957172) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742797) (lf 137998641578004) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 6272586616372495335436) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286731) (lf 963853892201398296) (lf 747674509326467084) (lf 286731)) (node (lf 12013838499) (lf 98966515908636) (lf 12013838499) (lf 12013838499)) (node (lf 7047159889) (lf 8265105214304626065460) (lf 7047159889) (lf 7047159889)) (node (lf 131957436039342) (lf 104461456883734) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155085) (lf 954862086109429812) (lf 104457765650454) (lf 1155085)) (node (lf 3288719403) (lf 9150548916650155622428) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1008918473160097850) (lf 5839167571) (lf 5839167571)) (node (lf 136905708339416) (lf 1130522265135022122) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 117656804606038) (lf 855780690384781344) (lf 14161240211)) (node (lf 3691307031) (lf 131954281152576) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 112157300310092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178789) (lf 666607517010395144) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 8855211858086892765208) (lf 8781623053369664536624) (lf 50031738740763)) (node (lf 105015575691422) (lf 864785693569187884) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101296856) (lf 16845283360) (lf 15101296856) (lf 15101296856)) (node (lf 3277151) (lf 882780299124572168) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 8191264172823892541452) (lf 1335435)) (node (lf 12148121765) (lf 7084324429206577840156) (lf 12148121765) (lf 12148121765)) (node (lf 927853687049044106) (lf 100061598400566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507124957360) (lf 1130514567479771162) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7527046286980976582794) (lf 963870384875814966) (lf 1071947978161569814) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1117015860944044090) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 1130514569895690302) (lf 3219847) (lf 3219847))) (node (node (lf 117108525703317) (lf 7114276875) (lf 999917870841004064) (lf 117108525703317)) (node (lf 4362526745) (lf 136353669906516) (lf 4362526745) (lf 4362526745)) (node (lf 1117015867454570648) (lf 963886875604074580) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244337) (lf 693629111553441800) (lf 3244337) (lf 3244337))) (node (node (lf 10478020867438799962132) (lf 8264961083723387158552) (lf 891820483728162884) (lf 10478020867438799962132)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 1130493675550572552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457387) (lf 8191327221019652587528) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 14228185172) (lf 7010456383720266088468) (lf 11074084997)) (node (lf 819750800901554310) (lf 9150395794262824747036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 138003608223776) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 7114014727) (lf 127550328799254) (lf 1302663)) (node (lf 132503030833297) (lf 123157382692916) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 954868680964603968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 1130522267282505802) (lf 3195149) (lf 3195149))) (node (node (lf 84023517438318590189256710) (lf 6641530511643681980440) (lf 882796791798988838) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 868454) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 117654590013526) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 6272631650169745866760) (lf 3162439) (lf 3162439))) (node (node (lf 4228128799) (lf 9150449835259330035736) (lf 8191327255104513048646) (lf 4228128799)) (node (lf 13758931139) (lf 819754094268170292) (lf 13758931139) (lf 13758931139)) (node (lf 59930565173291) (lf 137998104789004) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424633) (lf 666609716033650700) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13745036271621) (lf 16107044875) (lf 7010528441314304147476) (lf 13745036271621)) (node (lf 33538393350187) (lf 1080949679992553500) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 100062403969078) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 855775196517744678) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 105562445267008) (lf 747682205907861530) (lf 5436088337)) (node (lf 12282388627) (lf 12885426234) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1116998268758048832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 630578716770140168) (lf 3162395) (lf 3162395))) (node (node (lf 5972893717) (lf 112160387203096) (lf 882798990822244394) (lf 5972893717)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 131948912361562) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391829) (lf 7305676339897124077576) (lf 3391829) (lf 3391829))) (node (node (lf 53330676293661) (lf 963853889181499416) (lf 8781695132953935151192) (lf 53330676293661)) (node (lf 5436399685) (lf 9150449850652492824628) (lf 5436399685) (lf 5436399685)) (node (lf 7315497005) (lf 1130494775867523092) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 7453178237092054122508) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 1008889888743620632) (lf 7453250294686092181516) (lf 548899)) (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593296452) (lf 98963160776756) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129856946225) (lf 138002265882646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000833945388945089052676) (lf 98965106933812) (lf 122052099178518) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1116978477548650524) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 116555078336570) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 855780694075883568) (lf 2056413) (lf 2056413))) (node (node (lf 46731190542357) (lf 1008923970718318603) (lf 891817184522125344) (lf 46731190542357)) (node (lf 34638307581975) (lf 13690945612) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 1008918473831350348) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211559) (lf 74768938352648) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 7527082313574408159256) (lf 7969876249829001691198) (lf 85232590957989897477251082)) (node (lf 4362592305) (lf 918828888023990316) (lf 4362592305) (lf 4362592305)) (node (lf 15638225093) (lf 138001460928574) (lf 15638225093) (lf 15638225093)) (node (lf 3408225) (lf 8781532959386884407304) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 11543863340) (lf 8191327223218675843084) (lf 1597603)) (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 1116992771199549494) (lf 113263322349706) (lf 113263322349706)) (node (lf 958563) (lf 1130531060154433562) (lf 958563) (lf 958563))) (node (node (lf 385035) (lf 100064618659894) (lf 1044939574134423574) (lf 385035)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 131948912394298) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 1044939575007182910) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 123154631278688) (lf 7969849213937586257956) (lf 99516339626117)) (node (lf 8120705077) (lf 14362165334) (lf 8120705077) (lf 8120705077)) (node (lf 52232909840411) (lf 116555078385748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178809) (lf 7969687068957837836296) (lf 3178809) (lf 3178809))) (node (node (lf 86322065875085) (lf 9150404799263056248856) (lf 8781541999571487998020) (lf 86322065875085)) (node (lf 13624713411) (lf 94564845830188) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130507969201946632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375473) (lf 8781650052977196253192) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221601413) (lf 737291) (lf 7969687075554907602964) (lf 13221601413)) (node (lf 58827831877675) (lf 7822239228152575868956) (lf 58827831877675) (lf 58827831877675)) (node (lf 990904631520952460) (lf 7896161326730020814902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 1130494776941264932) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 136348502523962) (lf 1071975465952673814) (lf 1695903)) (node (lf 1080961229026328720) (lf 136351522422836) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 118755108257872) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 7822122132363240767512) (lf 8191246172719034187814) (lf 18143619768341)) (node (lf 11584834534455803985946) (lf 16643981418) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338139) (lf 1008923971121053782) (lf 6510338139) (lf 6510338139)) (node (lf 3293511) (lf 7969732104954111623176) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 8265060162915189489688) (lf 8781650087062056714310) (lf 6375596059)) (node (lf 13758931077) (lf 864790088797077556) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 1130500272888872972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 8781316788803793485836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 16643981323) (lf 882786896194338836) (lf 79174032212100)) (node (lf 59926672416805) (lf 864776896402423836) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 1008906378935009334) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1130514568285077542) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 112159514902604) (lf 7453340374375221149722) (lf 11879456905)) (node (lf 93091568025196665124454420) (lf 15033172026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 8265096220299510841420) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293467) (lf 7305541231908302716936) (lf 3293467) (lf 3293467))) (node (node (lf 5972893705) (lf 123155503644696) (lf 8191327239711350259754) (lf 5972893705)) (node (lf 35738356211759) (lf 8264961094718503436332) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 1117024657037197402) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539285) (lf 7231916385199915925512) (lf 3539285) (lf 3539285))) (node (node (lf 87046201075363972919820312) (lf 9150548914451132366872) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5973352519) (lf 918833286875807796) (lf 5973352519) (lf 5973352519)) (node (lf 62129856929871) (lf 1130511268542185492) (lf 62129856929871) (lf 62129856929871)) (node (lf 702645113813434392) (lf 8781343810401557757964) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1204357) (lf 810733703893778460) (lf 7453340366678639755276) (lf 1204357)) (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 9150593965840568942644) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 137999044313114) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 765703198936973334) (lf 112711552868493)) (node (lf 7449468967) (lf 1116978477548748828) (lf 7449468967) (lf 7449468967)) (node (lf 963886882651390098) (lf 117654858416186) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986733119) (lf 96764875636784) (lf 7986733119) (lf 7986733119))) (node (node (lf 86321931657363) (lf 117657073139798) (lf 1071961172301299744) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 131955086458956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930389) (lf 1080976068271980620) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 882780298318888968) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 8264952076524132401176) (lf 8191246185913173721150) (lf 85772310036618)) (node (lf 4362477601) (lf 9150503889449974857772) (lf 4362477601) (lf 4362477601)) (node (lf 15571108036) (lf 16845283408) (lf 15571108036) (lf 15571108036)) (node (lf 3514795) (lf 8560181037701221892104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 12214919222) (lf 81366008119316) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 810733698726395932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 864791190053584950) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 138000118136864) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 105562444922938) (lf 107757508788246) (lf 1187979)) (node (lf 11216124826914795126800) (lf 136350985551916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990909030104334484) (lf 918839883140268096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3482023) (lf 138001863278660) (lf 3482023) (lf 3482023))) (node (node (lf 6641530511650192507012) (lf 9329000550) (lf 999889283538616356) (lf 6641530511650192507012)) (node (lf 1405189058061565976) (lf 835674) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1558297154224209946) (lf 1008922871877861460) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391803) (lf 882780298318970888) (lf 3391803) (lf 3391803))) (node (node (lf 86321998758028) (lf 1008889885857628184) (lf 8191327254005001420868) (lf 86321998758028)) (node (lf 14161600707) (lf 9150593961442522431532) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 137997836746760) (lf 7584161895) (lf 7584161895)) (node (lf 3506545) (lf 6051198665889813790732) (lf 3506545) (lf 3506545)))) (node (node (node (lf 73735) (lf 1106022) (lf 765693303332274196) (lf 73735)) (node (lf 90068884532267570048622602) (lf 819740901202378780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 954863183674900534) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 1130511269615927332) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 954868679756480523) (lf 765696601867157530) (lf 1140957193)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962176198) (lf 1008911876090445888) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293455) (lf 138004682096720) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 702645111867277336) (lf 1044926379995037734) (lf 2214797335)) (node (lf 4094124077) (lf 7527082324569524437036) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 1080981565830119510) (lf 6376054815) (lf 6376054815)) (node (lf 3195211) (lf 7231871349203642138632) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 9150503878454858579992) (lf 8781623067663315697738) (lf 12819095707)) (node (lf 6912925767) (lf 1116991671687921716) (lf 6912925767) (lf 6912925767)) (node (lf 13355938164705535279146) (lf 1130514566540247052) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3416479) (lf 76971182833676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 864785690750451719) (lf 909808493958610964) (lf 106507)) (node (lf 95119232770189) (lf 918820092736274460) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 1080963973644107830) (lf 6510223439) (lf 6510223439)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1117004867103031372) (lf 8560262112390119358490) (lf 1812111379)) (node (lf 99517749035156) (lf 16643981370) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288981) (lf 9150539935839179931724) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 8559919828922833928200) (lf 3490077) (lf 3490077))) (node (node (lf 14496768148) (lf 136349643374616) (lf 8560145030894435418160) (lf 14496768148)) (node (lf 96111964126363120197550110) (lf 94564040261676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 9150666047623862812768) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473751) (lf 7305766411889671651336) (lf 3473751) (lf 3473751))) (node (node (lf 1335331) (lf 1080947480969560088) (lf 1335331) (lf 1335331)) (node (lf 5973270537) (lf 7896161325630509187124) (lf 5973270537) (lf 5973270537)) (node (lf 7449960551) (lf 1130525562193559572) (lf 7449960551) (lf 7449960551)) (node (lf 10201686040) (lf 855760899175350284) (lf 10201686040) (lf 10201686040)))))))
set_option maxRecDepth 524288 in
private def p40251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c71c400181c24b0403f81f30e061c1435586af0dc61b3c04a8001000a053470e530182aa05ac0b892459c02371c02c9244a533094c97f82891d2a379497e8e5501c24b04153807f25ee0084014803304164b7473f8e3900c60a5c0d3929925e2055403981711b8d4a666f282531caa00cc96e8e39034e4bfc74a8289041639fc14b8063006e0384960807f01ae078c21b8ee51c3a3b5495881010a6e4a6297fcde504a64bf472a80e125820a9c03f826b04f609a47348021006600dc02392dd1c72069c04a86cd0d561bbc97f838b01ae078c21b8ee51c3a3b54080853703294bfe96e8e6904a609ac32a839105f637940238e5501c24b0403f86971c72070c0d38095141e1b3c17a86af1c021c1409f815503e54bf6143828b01160ab497c52fb85164be61068268a5ef094c06180c507160b2c1d452f5a48211347658ec307de3b7a3a7c7d70e9d4a660ca80bd0de21af63ec86d884a71af49618e951caa4b0494c80c303c6077c7728e1d1c724ac40af92b525a20404030808325be02f412982550326329437785570d564bce38181f4a5bf040403092dea5e30e2c06d839108b64bbe0f992ed817a4ba695c8702a5334b941818e5525824b8c32a86491c3a01840af832305620e2c1c883a92532053437186ab0e064ba40f980dd01c2039c6f28dc725d7012c03b52e983464b9c71c92b5034e03d46f252e78112067295ad2b5034e021c6f252e5870e0e3c15383a8a5c71954324806906462eba970c101017a4b7e36b86d90db61aac35786b30e061bc437381f5032a15540a752dd83be4a5296dc6e925b31ed438d52d7829a01c496ac6e325a71f5c36152c381164b0a968c0ef1dbd4a6607d8101253148b6046922ca59f1bac102823b259b1ae438e52cb87164b261588322a58f1fb43d5c7df0f554b1638e80bd0d721b7a961c2ad04c94b060e68e1ca57f081411d52bd857a4aee05e872d25731f5c36b52b781e20af439686ab0dae02f422e845f25214ad60d181a5034e38046f292b380a602a2958c46b08ce4a4676592411da92ebe06780d1071d1af65d786bd25214a869508076a55f030c062838ea523195455f8aa9156a20dc555832d06662a9c4b282fd024204b4506819f25214ab603482b1254f082c1234baf8d7a2ebc00d8021049639fc554830f1c392ebe5d785c50b761af4953859d1d860dbc9528dc715522aec55e86730bca101c929d2530d494a9e32a86490d1a0bec5548ab5154e0cac4b2851d0a4a159c559855b1dc94a9603392a4975f192434546bd8d7a371c03392a68d7b2ebc324868b175e0dbc2dd85c5157a2ae435e8abaa55701a4158820b04913b9e3f887bb8c461afe35f87ba975f3b9c5d78abea553154c2c546bd8bca164433786a50fd21fbc36086bd0f6e1e9431083fb0b694a9e95092a580ee030c06280f725470ea41c552a18ca2013c02885a4975f16ec5d784e906de4a7294fc0f300e94a7633386a5240b48143434ee7957e3b9c2e1862d15794a6e011803704694a6694a8e38a52f03cc03b5295811206825d7cbaf07114a460c68e38975f3b8c329864905623874948929509c63b2c2b384c71dca2ebc2ab8baca52b01a4949803704914a4e329864907ce0fa423b84e0a5233b8c70e86530c924a442718ecb098e2aca948c0690ca24a44124820b0b494a461da869707ce11dc2c343898caa19241914387871203541c3528f856a184c06b838aa51b19fc1768320a49f142c24385c3249d4a2e28a868ca513085410b865ca50f07ac2bf5285813a1162941c6690b821a1a0d7c18d035d4a0633386a68e671f7c399527f825a49ea93ec67507be134293dc2e705f949ae06c856e8b031a542c0926b0fb949e633e868ca4ef49b42bf5233a46600e293ac67b24e7147434652718ce61a9a937c57d24db1dbc935c7df0f2d49a624a85170a9a04bc25d526789e60f7c8e947c58f8a191a37ec6fd0ee31f443b852658f161e7c3a147838fd61e0a931c7830fd61f2a930c4d124bf1db43bcc7eb0ef1497616882c901b5496e2a7809d0385496633c84f70296134a92bc54b07a6114292ac6a324a71884928c7e90fd61eda927c6870afa1f3c3e88798a49b1984276848f0945492e00f803507b54926045820d248f0ab4131524580ce03dc039524380ce01e2217c3bd085d49060468471077a10da91fd23f1f4e0fe47cd523fa4763eac1fe8f98a47b1c543eb872ca477103c1fb8f9ea47301ac1f352378f6a1ba291ac0cd01a600e2919c20f04221972918c06b08e20f92917c08d1b8648b62398436a45719ec2b352298c5a18d4154922788f6036a840c54708a941f6325865709c1411e8409047098e41f2912c45d0919488e01a83b90776051c17c865ca443151c22c521f80ce487607b8076a437019c03b44e585521842217c08d08e210ba26fc4e50c9a137a90cc6970b1d485e6de85371b8515ae03583b507cd159e2b580d70acd485624d849d0cb60bec909c233045600e2908c653241f153c34c520d883e179c905c53b0d2a1e0c904c7eb0fb51cae157826484f309e434a872b0f7a1f8a903c5470d3148163e592038fd61fa2900c497093200e28ffc5e916a917e61178ad48bef17dc2fc80bca3fb1554249853aa3f747dc19891f995ca13d457051f7960a13d458451f586622baa343c65f0d0d47ce24184871a35) (ReplayFast.packedGroup 6 0x4de69208ec699d733ac2fd8ceca6ef07340e98e1ea6eb00fc03853739cee16cc76253718fb21b3a9b7d2bb057d4db618192bea413191c34a92090f814dae9b386a6a6d3197c94093678d2a48243f447e18fc21a529b2c05501511c5e0418063040a4d2c12e87170fb21c8298ed31d0e314d8e0e581a7017a025c9b0c6d70fae1b329afc087009602a29aec5f519614d6e6b78cb3031a2a729acc697009601340e246e188d211b476246bb817a1aec37053578d664d5636d80bca6a71f243a9535180c6019473a534f88e615c29a6c1ff04d14d2e102823ca693055403a42538caa19241918252a68f0ebc26783e0a68b4a541569343806609a299fc2ad04d14cc6234846d26473a749208e9a90ff490476446af90fe4bf496180010d5e4c8c6ea532f8dce0532995c0fb02024b7471253239d02038c03f829505620ea471f838b0392078c0ef8e0b1d224cbc71246af800221fc97e82b100d21a5c041829b26620ea41c3838b0606030c0e481e303be070c99f8271264611bc07182710d5e3814701839f26554c8e7278e3526464cae0d38a2e8d5f018414d8083017a1b6c35986e72656053435781011c694cae0aa815b02be37ac999932a8d5f01840a681510026040426786af268338b49208e2ea67f373c6e58de31b9a03b4030815f08de4cf6080931aa67701840748163017a1b5c36d86ab0d661b0c373933980e200140a65337809e486a160c2c101794cd602780768e631cc42318dbea663000443f93311bad4cce0268072a6630a6c04182b1075239041c580e10392078c0ef8e0d1d4a389c997c15f08de069c970487fa55621fa996d31f01794cae0308e1f1b5a0404074816326374c6c05e53298f921b9a676ccf10bfe33b2993c20b264b01a41245323873e393a990cb0d0bea2c3a98fc6e7263b1f2436d531b8dba48dc0a6531980ee36d2398c295261e36fc05e861d05831b7c16086b98d721cc298bd3171c6a076c701531783a6075c70d53158bae385a989c08101063892987c0f101d236fa43fc2b110fe4a8a986c5ff16d14c0e71381d31c194b0619e814d0e6e37b63eb86e290ff0ac404392c1050a000406181c903c6077c9818083053621fc72d8e071c4238ec73380ed08de37b40af92e09bdb021c0d181a50152014c6f6487f80020ac404392c126060a6c04181df03c60724061828510fe39047138e0d1d4a11bc97f8db5009602a40d1815f25c203bc75052e180c24b8297fc0610082039c0ae92b980e202f495c86c290ff0004158808725824c0c10181df03c60724142826d25fe0ea41c3830310fd4bfe07680f11c9921fe14d808310fe387c7028e4f0202018423786af017a392436d92410d66391c37384cf02a521fe14d808325fe1cb435586d70e3e09741cf887f2617180c05e52ff85364bfa981c1df03c607247408e251c163a4471f829501020404030846f01da02f436d86b30dce0ea498183868deb1ed437a46af8536020c23485d71772097439086af0db202f40768e1f0a6e393a96fc0c32545397e72f8daf07ea3982360cabb0bfe2ae2129c3a9070d00061298001010e4b7c96882b10d820a14960c21304d11b0696882b100d24b7c000808704a61954324836f057209f474a82fb25820e1c1c782cd01ae078c0ef82471dca387471c8037086e3b5429b8ae316822b345a183110ba20cb43528b450fd21a2c36085bb0f6e188a960cedf06064b4470e80611caa4b040af930d029a1b9c35986db04a6000413e8e9501060ac434b80ef26160e441c581e31dca162c9588579017a2d2412c8af6a6174b441588e55258238740af830300c24c340a686e30d561c0c077930f1c72000496f806926163b0c02b865505f607ec0f9857b034606947718e01096a051c988c03304914c3e0ef92e70716068c1c881f2a61b03ec08092dd1c714c2e32892f787921692968d2d12582395294cc30307224a62968d2df1cd239fc10080630002021c97b825326163a9c153827d1d2a020c14b92d1261a0e3c181823b0e321f2497186db01b6116c05e530d84a6000413e8e95052e020c03181e31dca387495880bd0db61acc38c830f257d4b469688e54a6174b7c7348e7f04020004043825304d60ae414282ad04d200cc96e8e3901024c2c98480ed1ca94c2e1568001010e09a401492f708b64ac406d81e31dc94c261488063017a4af436d83910d660e1c38c9305860608ea96fc00104a609ac13f82811d2a3a9c041828f25be07240f18ee51c3a3954958806101da02f436d86b30e324c1473f92bd257e4c1e1c88303070d4c1696f81c90002094c13f8e9501060a04753828f03c63b949588e1d00c2395407680bd0db61acc37381df1c72040406a80cf0416091c981c30302be053296fc00104a60a0496f82b125454b7e73f8e5525be4b92969d2d30e294c060e9814ca5bf000412982811d4e09fc74a820500c603b4147826b25bd4bfe1cf82bca5bf0e7c1819299857a48f411d52458fae1c52372c06700e5000612986e50116032400082888dcb379412992fd1caa0384153807f25fe3a5414492990002033c0f181df1dca387471c81a70dca05540ae815724891b96080806125624b0496f80bd052e39fc1238303029a1b8c37286ab0d5e1c0c37881f50aae0652000c25325fa39541538de504d60e3c1c5830307224c0400081a3034e)) (q (ReplayFast.packedGroup 6 0x390c75a80e702ba01c436186c70fae1f243718707029a054407d85592871394e729862b1ca951161ba8c2ea88739249208e46a8831c2437481c90192017c0ae814d02a203ec2aa9439833e068c0fa41698392032402f815d029a07cc07d9438816f02dc0b452e9817a4ba40fd416983be017c7028e1101ce0a740b483a728660e6c9f0943f86f622f29f0ce0503be38441cd81e11c3650d40e480d5017a1b5c3eb872d058618549f0416983c2386ca1a81df1c220a7470280e70392035c06a80c900be50ec05e86d70fae1b340b48dcb007a50fc9f68de7020e067c0d18097087210cc70b843f1c3150fe0b48dcb007a078470d943503be384414e8e0501ce072402f80d528764ae2a1ec26b05a505a60f08e1b286a077c708829d1c0a039c0e4805f01aa50ec05e86d70fae1b0c9de8de7007e05a4038543b810601fc70594251b9550d6233846b1c2e490470a40b783be0354064805f062e4efc72180e702ba01c436186c50fae1f6436b86e30d9e50d405b8291052e3a6474193c1284a09a41358dd900660254a1cc1a3033d50d60ef8e4302ba039c0f08eb50392017ca1a8df501fa053c2678ead24823abc042943788ce02f2a1ac1df1c86039c0f08eb50392017c9de8dd900fe02f4233846108d64de475754339d320c5c706542f852e081404186dd0e3602f412186010c2650baa18c1cd25ce02240d081070d2e071c07a80fb03460a5c1028083029a1b8c37487d70f6a1c0c36e871b03ea02f4121857301120684013845b0c02036c2b682a9285f4ac4772542d854e4f0aa15d3cd190d1c9e3c88726a5f318ac3054e5b9cb63a0404592f8a8530aa43095427a84e38e2a0ac20d2829509e1a78e94a84b021c13e8264a8474d8405e542180aa09fc1068234a83f0aa4316541d81ce38f2a0dc0fd1c115066740834f1d31505e04593e2a82b022c13d8266a7db05649f6538da71a07caa09c34f0325504607380df1c8238ec9b28dcea81f030c169540da7161b42a05c101029950261a7825aa80f124c2aa853ca80b01a4953540383be0a9c1c554018106096a9ebd3d7017906760448697054a0b4c06180f5033a4ffe94a8107038d4ff6145828927f70a8c13453f98caa19240bd93a506414fde36f80bd08c2119c23593791c914fd63f6873f8fbe1cfa9f9c05f01ce07340f9814d27e34ca438353efa52a041c9d98de727db05a470253eb80ce013490e53e98986159c71a53e78caa192418f53e58e4e1e4436a5365810e03d414093648d771aec3b553e384260aac13453e181ae07843078e1b0d4238729efc2a5048d4f7634a87cd0fbe1f729edc01f0096071c0cf53d9a5da07e29ebc7b50db905ce9eb8e0502e636a29ebc16502c236b2999c36f07494b2e06180cf26654a9e15292a690cf1fb43c2c7df0f091f3e3e887ce8feb1b7c05e42e595f60b941b7837527ad0b9657d88690d2e19543fa82e51c3e4e940ef92dd033a38146f5801f038e219c9ec82fd0fda2b4c3ef835d05c21cfc1aa486790ce25ec94f81591b590b963fa93db12f60b9457d865527b21fb43ef873f2596044c17e927315a54f6e17287f502d64b2e70193a51bcd4b063c0879f0fe50b96172815f12f51dbe3ef876e85cb1fd41728391070e195432492cb16821a5c0ef81e327b638d2172c1cd15f619540af897b27b21fb43ef873f05ca0d841ae8a2315a6219609682fc85cb2bec43293bb06aa0b9417092c0a7b32d0434b93d916ae4a042a993db8aae156c5a48b370a3616229ecc6490d1a14742928b37278e2d223face430fea4f5e1d28b0ca4e70d7417083548feb2bec32a864906b61fd49dd832115d11fd67088b410caa19243a2874d0fea057c190897b15d249c4198855b16ae49cc59b53d5886e3aba9e7c2691d054f361c893cf27994f4e9e78c86a7a3018c95f823b269a38929e7c37b06ea31129e6c37918694f2e16193c98c2a18229e3c6710ab21a9a9e2ceaf08d23aea9e0c08927814f0e0ef838ea783099c132803301aa4a529dec08927794efe044803d007e37646fa93bd820e06dc0cf53bb85c60dec1aa53b382ba05646f547db8fb61a523f4c7eb0fd24a02360d3b30d8200029dcce250bae38ba90bd2171b554ede242841f1d9915760c7855d1c694ece15a93b307164ed615c83a8a7670ad49d8c0d70c254ebe0809382a75b0a3c1488e6aa7570ebc00c53a9809a490a9c2c46b08ce4e129d3c0f326bd4e9608392dca567030c06492b29bd34e946f48dc9034a37326f4c1ad034e37a29d2cdeb1c3e06ac6e753a39c92073470b5377a6ee380c0e58e04a74338fc0e68e0a8d7b097405e86bd0e411c7e3eb871ea73f013c921539d88da11a4231806726f2377c9cdc04b252d1ace74492411d0d1aae0318295017a1b6c35987190dae1aac396934b257e0c0c1c383910bf60b0a984c08b055a0994134826b03fe4c229ccc063257e09042d98e86a72f02f49cad31d257d4e4e3e48718a723382c6f88db3271f05640a6538d8e0e4e2e3e486c6a6eb36f49208dbaa68b018c9ba407d80fa02040418e231cd6077c9a2537fa6fe01840a6814f0606130c1c3839103f615cc2b385591cf94e262eb8e76a70f11a423693859cee490473a538380c202f498f8152a6ff03ec080937ea703130c26785711cf91cf63f5873ca6ff4b74711537d81ae0e3a9bdc30f18f5) (q (ReplayFast.packedGroup 6 0x68c0d287c91bde1d1c959945b1cd60a64a2ec34f06fd0dde1878376a8b709ac02f942504fe39b472b829300820af4038938b0e5d515e05b8e23010205a40ae80e703920354064805f034e07cc9d68709069e1ed473586d304ca09ac01e8094a75b04040409447032505a61c8816906060e1c9d6831728a94f3e06a80c903fe08149e75455816e079475883fb0822515475684d91d65515606b80cf07f6101c7568ea9076a0f92a28cead07f63ac2a23c6f30de21f243ec86e70e0a053ca17c1f5098615cc2b353ad872205a4181838706ef0c3473841698722057407380b70392017c0b483771c460204a0586e30dd21f5c3da86c30dba50bc05e93ad1cae51060208070a75b039c06180c900be01c401d803d1ba64d940548e6d04fe4eb29f6c03d27d950be06b80d5270e184c73f437786ee4efaa0ec29725ad4efe0ae80e7016e072406b80d525ae0a7c3098e3886ef0724a0d837702ba039c02f940b0dc61f5c36193bf1bae00f4038541b82ba039c14892d6a77f017c0ae81c928161b8c3eb86c301ce035c06a93bf25ae01c414f80410c264f829f6c1a701294f8674a94151cd14efe02f815d0392502c37487b50e4a1c6c36e808101ce035c06180d5040a0a5c05e824305a6184c135825d04b650bc300834f03c63aea72dc1c901ae035472d8297017a4ef699886131d4d05a60b48697016e070c1bbc05f02ba07241bb940b0dc61f5c361931182ba039c0e480d701aa017c96b807105220a5c14f80411cb65094988437782ba039c05b81c901aa4b5c14882971c4e50947124169816e068c0ae80e70392017c71180810202502c37486e70f6a1f2436e86f3032606540b48e77248239d41b9c3fb1cf105a604081c90caa192429b8e7d03c60c9c73893cd06e6108405e40b78392035c06a80c90caa19240ef81e1016e4f841bb8169064e50747388e7d1c7a513ca288e6b278209a41358033006e067c21b81a31cee02149de839b288a39b4a2094250f6a374c3698094a77b0574a27941d03e64fcc384941b0f6a37bc36993bd012a374a0b4d3e103c2035c06a941728aa1b3ca2381688d9f1a5c32486530106021471f8e890d66490426784e70b163a2c2bc891682d3505c1bb93e103be072402f86cf1d0638fc073815d277e02f436d81690f92001499753bfa82e035c06a82a12623184c74a4169a7c2505c71f815d01ce077c741945506ee072406180d50192017c36b86db0fae1f2436687030dce05340b480fb07220e6c0cf8e8103460b4ca2d826b01291b3e9f0816328b20ddc9f081df0392017c3678005277e053414c932c8d9f035406780c90d9e4c440cf46cf80da515c9f681df28ae518c0d1945506ee4f840e4805f017a1b5c36d945b0fae1f2436787030dce09c40a8945d1c81518e14c828f1d31515e0d1945503be072406b80d500be515ca2c945b017a518614c829b0c263aeaa2fc579099e3272a2dc37727c2072402f86d70db61f5c3e487030dce05340a880fd28b651762ac81f4a8b7373c9de8deaa8b3039c0758e4ca8af068c0ef86cf04d60e940ce46cf81be51541bb93e103be072406b80cf00be025436886cf0f921f6437386d902a202f426184cf05320fac7565455a82e0ddc9f081e103be072402f8eb51c9e3a4407380830532515405e86d70db61f5c3e487030dce0e640b4545583c2035c06494531da24904760c4371d920edc1fa8ec086ef4f840f081df06ee0c3475a545381ae035423486131dc94fde2eb8ed086ef4f8405b81df0392035c06a80c900be4fdca0e8e711c7a05749c2944f28a239ac9e0826904d600cc01b819f086e068c73b808506ee1f6436780951ba65094736839b05264af21bbc6d90e0a02f41bb81f2a8a302dca27938527c238f40ae81df1ce250740e4805f01060a6495c544f807a00fc6e993bd1bdd4fde06b80d5288e4fdaa26c2a11d29512e1cd82c2a7ef0c0c9f081df27ee0c34a254e5f81ae03240368e63248210dc1db8e5ea897035c06a80cf01923abc21b8037049d4fdea0b93e1030e0b940ef93f70bae50e61868e82a7ef0c0c9fb9438a8770c3475d543981ae0354067824f0c26082c73453f7810a505c9f081df0392035c06a86131d76395474a829925fd4f8605b818705ca3824a0b8e0b1c26385c2eb82371c39384e06b80c9248210dc70a86c7876e0fd4709423781ae035430940b783c2077c0e480d500be02dc3638e051c22386c073829d286a08dca1d80bd0db61f2438c934d81aa032495f823b269a382a11bc1df0d8e384414e8e0501ce02dc32a8649046e0c9c02f83a71c1a0e6c45393e08d8f01b4a1c86c727db039c9878e408d8f02dc0f081c900be1b1c14e92d727da05746f58e4f277a373c03f93390e3a1e449fb533981aa032495f823b269a38fa96bc05f26721e4438e823b0026001c96b5439816e07840e480d50192017c363829d289650e4727815d26721e4438e92bf04764d34748533980be1b2c3759338a8971b1c14e80b70392035402f80e701be373c9de94251bd638fc0ac80fd257e4b6c0a654398d8e0a7405b81c901ae035402f94390f6a1b7438d823b001e02f4a23c613256311bc95854398d8e02dca1c9441288d512698e8240a88f035c06a86a11caa183c72984131c9950e605b81df0caa192411b832715c51b1e05b81df03c20724064805f277e) (ReplayFast.packedGroup 6 0x520e02f815d029d52060d38e3f1c76080c13a825aa8ff02dc1b781e49bb7016c02983f51bb551f6037836f01aa033c32a864928f7082ca3cc321048d51de104820728eb17bc904547380de505c05b947185ca4ee471c442b8bae10aaa37c34d068e48229d6c0b700de505c71281c900be382c0ae940b275a0dc40f9544d85325132a36c3f51d0951ae11b846d08be3b7aa34c15d2759519e14c8e3ea77b058c0a745fda8ae393a18dc06f01ae035418d85fd1d32184c35745fd8636035c06a93bd0bf951961b692088d6f0a641a78015002e066421182608bfb02dc037941726260c6c74082990392017c05e86db0f921b9c05b831b1c4e072402f8e411c1a0574080830d02990c6e11b85fd00de1abc72186b700de505c35785fd016e395470f8e3f074e0d3c64385d706351ade03785fd0d5e0e5c721431b81ae03247249241086e391c1db86b6862b0c6c18a9208a86b490476853d5899e4e0a990c06f282e3a0c05b931301ae032402f80410406006412e83ab0bae4f522fec39f286a01bc06b80d50c1e1abc1d394652642505c9a080b72626072402f85fd256e3b7a997c15d02021f2499745fd816e01bca0b93130392017c2fe92bca643035c06a860f0576519c9908ebaa8cf0aec57782bb01ae035430780b700de505c9909426a8cb01bc06b80d5286a183c35783a7282e02dca32839f19ca322467882571c4a3a0c0c8818d06f6382c9f9c15d27e55196037941701ae0354a1a860f0d5e4d041d380b70392017c1cf9313058232246788603284e3aeaa1ac2370c6150460ae940a8dc31b8476584651da94fb636b80bca69b0e6c1a78b7aa683518c1498e82a6730e7c16152c5a626389472dc2050bed3916233846b2681384e1a78ca09b17069c2bc8a1e99d733ac14f82a11ce133ae73f829d1d7521fe1fa8ec28e8f21fc7684715876e13361fa8e2a8993133426492088dab3a141fa86b28d6f0fd472246018b6639e21bfc3fb1d590c6618c8313241101f62eb8ca480df01bc05b8e0300fa386c06480d701aa0dfc7058269006e10dc70b85370d2e381470c858b0af22cf22fbd2c504790dfe03780d701aa0dfc0378e09052e01f470d94350bee02dc70180811b16072402f8e131c2e14dc2eb8ca50d360d241a88e0501ce02f436c87d90e421d7c12e8429085617bc1d883b324110dde3c8871d047901f603781e31c2238141cc806f1c1217dc05b8e030102078c708829d1c0a039c32a8649064e072406b80d500be01f411e86010c26383470e85b31c2a490470b8469017a1b5c36c87d70fb21b3439083771c160d3c2eb82608c0317dc05b8e03010238440e482b9074e4f4c11b8e1d0c021ada2fbc0d5019207fc10282691c1501f602f806f03c6384405b8e031c123814073807d01020a7432a8649064e072406b80d50e3a1c543c887d70dbe1cb436a9433074e0b0c9e986150bee183c70e46d580de381407380b71c06020470481e31c220a740e4805f0e3a1e4436f80bd0e321f2439186d501ae03541bb8e0b040a0d3c130860306ff184c70e4377816e380c0408e0501ce03540648265284a09ac9f68dca80fb020414e81c901ae0354064934d0e3a1c643c887c90dbe1d1c05e837f069e382c1348037086e385c22e8e1880df072406a805f0caa192403e8377282201bc1b7829d062e0c9c675946501be396c99c8dcf0e3250943e48e3f0e8e5172a32c317053a07240b192d6a88711a423694429cb70c5c675836f074e05a472d8c44a8b70d3c56c544584d60992675c0b71c3d01be037807d1c851ade14f805f01d202f436b86db0fae1f243968719058608f430a85f319d501be06a807d28ae393c1bb80b701ae387c35b806f05220a5c14f8e411c7e395496182cd0c1d01be05b8e1f061e01baa08c07d016e5114a2b94111c3d515e0f18e42a82301f4a228e4f07221adc72152d98f86191a35bc10106ee01f406a805f0d2e0e1c18192d91c9214dc0378291052e390471f94251b9e393422a843f162d01be02f810125b2392429b84670102072406b80cf00da4ce438e87910dbe1adc37586f7017a502c0a98195261e01bc26184cf0346391ca08820107ca0eac00c52d98392035c06a80c9248210dc7238037099e09a40a98e3f0dd20a5c96c92bea88b0ddc32a864906de0c5c19393bea837058ca0553bf86ea2b6272dc317053a396a9bfc205069e4c46135825a9cb702049888e471c9a072402f80eb08be396a988c0810392017c9208e49084239340758e5b817a1b6c3e4871926710dde03e8e3c84a70de4a224169987e0dec641407d816e072406b80d50192017c34b80e702ba05a41bb81e31cb6388c73e938504a64c441818387277e39fc03e8e6b04d2509401b8dd3038610dc0d38e770a6e287203ec07d053602f436b86db0fae1f2438186e726fd4efe73e80d701aa032434b860f059a099473c858b1cd615e455b8af704ae2d22988c16906ee396c0f18e7d016e388c0ae80e70392017ca0586e30fae1c0c0fd85791cf1094e12983769cb70c3c9df81c928360574073805f01020404a0593f30dc61ba40d387d70f6a1b0c36e941d2622396aa0ec05f28814c460ae80e703924c446e89415283a37521bbd45503920ddca2b815d01ce0a7496b545786ee02dc0f2816902ba039c0e480d500be388c73881012816515c9f986e71ba6)))) (q (q (ReplayFast.packedGroup 6 0x14dc70b40bb831201bc0e480d701aa07940f180bb1cbe37fc95981a92482184c9e2834f26224b8435853119c3a11a470b52e180be51a20d4c1e3031202dc03794172626072402f8e471c2a06a4080815d288d4acea0b86130b99397ea3094171d06184ca264dff817607940f18189016e01bca0b93130392035c06a805f017a1b643ec86f10e4206a492086130e4637fc0c980130202098498a8e1c9bff079405d87230db61f2437386d70fae1c0c0f181c903220d3ca1747238db61f2437386d70fae1c0c0f1806f282e3a0c9d68e3e835338547438ead0202504a05dc1a9046e02ec358d4431ca902ee03794170312173405d818b031a068c18d80b72626072406b80cf00be06940d38dff08c611a49bc8e171bf6377c76293652566398c13580410406096c39187c90d621b9c00c94830756130c1f24dffa522117476f4da38f921ac22e6c6b308d23a520d4c1e503c601bca0b823703520c56a269490835307940f18237031a068c0c4831b016e01bca0b93130392030c064805f017a1b5c36c86db0fae1f643e487030de21c843af86e71bd637dc92081a91caa515c72486b70bae109c12f8439012609ac0578dce8353062c0c681a303c6062418d80b700de505c98981c900be06a40d281a71bfe0574a41940b0986124c18185670ae607ec6d18e5f0b9a17542eb8eaf1b3a0c5272fd3cd28a9368e1818da31d764a449e685d90ba20c526ffcde71b964d94a434df78346391c0d281a71bf237749b292b3262239826f5c0b700de505c98981c900be02f436d87c90dce38fc705815d2872502a38acddd26ca4bfc73041e5831202dc03794172626072402f81f51bb6079411b8001053602f436b86db0fae1f2438186e70e2a37ac70d948f1c9d37ae38a806f282e06240fa80b703ca08dc000829b1bb64c4c0e485371bee49047248deb1c2d37de0c480b700de505c98981c91c8e38546f5c15d25c11c5605b806f282e4c4c0c48ddb0392017c0fa81e5046e000414d80bd0db21f6439081a3031a37ac38a8ec89bd706340d180b700de505c989831b0312376c0e4805f03ea079411b8001053602f436d87c90dce1b643ec87210a6e37ac9208e49034a069c6fd8ddf26ca4acc1358df69bd7062c0e48e471c2a156ca414ddb81ae035430992b11d92514ca1a47159c9e49040d281a71da237fc6f185d7256609ac12f46c79d5a3ad492085371d5d07d635985371d21062638a8ddb046e01bca0b81890d8e32940fa81e31d063aeca4685d71d5d07d6363946b046e02dc03794172626072402f9481017a07d46f594848d8f06246ed81c900be397c36381e328ae51a470846c7a8d608dc05b806f282e4c4c0e4805f0d8e51b405e46c79cbe4c8408086c69cbf08dc0c58e5f03c651b4a2041898312376ca358237016e01bca0b93130392017ca4a81f5017a524ca40c3dd0c92194c27381e5290200020facddb016e01bca0b931303921b5c36c87d70fb21c0c37881950202384470281e31c3605c40fa85791c3152560c48ddb28d608dc05b806f282e4c4c0e4805f03224c8405e946d2927078ca48ce8305363aeaa36c06f282e02dc06b80c903ca000414d8e910a6e3a2421b83b728d94c866ed81c90dae1b6c3eb87c90e061b9c99081e3285f515c708815d285e520a990c6db0f921b9c36b87d70e06376c05b81c900be079499086c7291f0574983c1f3260e502a363c0d70192386c29b8e170d8e10daa46cddb01ae032421b948b87ea0edc7544189831a0624a42ce5f03c608dc72f800107ba01bca0b86490ca6139ca2094818536382c74884cf0c0a3542a20c31b00de068c6ed946b016e505c98981c900be02f436b86db0fae1f2436186e72642069c9de9483099e378c9b292ff1ccd4ef602f8dcb02e24d94a208e06a643072402f85fd1c0a133c9de4e5f8346376ca358237063602dc03794172626072402f8e831d76390c14d81a5034e02f46fa8dd90db24d9495987d91cba09ac35687212641376e6ed87149bef02dc03794172626096c12f82031cd2175c72f4715846e02dc06b80c928e61c5421b4ddba90a376c05b806f282e4c4ca3581c900be08dca2680bd0db21f64378834f032637ae08083fb1c31376e05b806f282e4c4ca3581c900be08dca2680bd0db21f6439086f1018603240d18deb1bb637a4a3e834f07ea066400980ff04b637dc1358057015151f671f81a51be1376e6f581a3016e01bca0b931328d6072402f8237289a02f436c87d90e421bc406180c9290a0d3ca3e81992902004c6ed825b04d602a41fd8de0a90b01bca3fd4171c770fec7454deb9bd615cc71d948b031602dc0379417262651ac0e4805f046e513405e86db0f921b9c0d294851bce124ca3f4e3b9bd615cc0379417016e4c4c11b944d28d6072402f80bd0db21f64390818d0db61f24a3e94810316068c37394871c76132ca3f948b87f63932a3fc0b700de505c989946b0392017c11b944d017a1b6c3e486e70dae1f5c38181a902ba502c0fd830307f64f3476f8e8b1b3e17342ea83149bd701bca0b80b7262608dca26946b0392017c05e86d90fb21c840c686db0f9251f4a40818b03461b9ca3f8567098638eca428e051bd652260ac814ea90b0694a418de69c7702dc037941726260724a4394831b9e38fca428e3aa90f382c6e58e07290b4acc988c2032621) (q (ReplayFast.packedGroup 6 0xfd4754447d8daa064418c8ebb0352061c34b8ec108fa0a5414f8e6d1cf250946e9858b0386362c71e447d811a09a401b84350872099413592412562075c040805f017a1b5c3eb86cd0ed239a423e9425014e18c42ab930726b6123473c85b31d8d4c1e2fa85fb26ba063454d4ebb80023aea36ac319035249040c892b103ae020402f8e951cd63a0c14f86d51d824d5c98346d58352023406c8437076e1b52983c719053e01bc1c7830327310c6618c80d9260d4eae07480eb1d414c1e0c881a92482023421b83b725eb1a8443fc87f1d950c667608319282e51fc0fa4ec181d2037c0758e8b1d4250946f0431983220dbc67581a92562075c040805f017a1b5c3eb86cd0d420c62734c03d013111f66f083fb1bb90c6604680811d2a0994134826b006e083421a8e6908724bd402080991bc906a60c885371daa4ac40eb80811d9a03ac0d4847d1d120c6475782b1054e39dc3558e9c88fb3b5415686a11d5d06a629b8ecd01d6064476a92b103ae0204037805f035211f4744829b017a1b6c3e486e704e63abc1c7830303ca5044724447d80be022c9f182691cee00a401b81ff053e17dc1f39372835314dc76680eb03223b5495881d7010201bc02f847d07ba06a4744829b017a1b6c3e486e706321b1c1c783032836079218cc53704e71a8476a426f861639da0d4c0cd032214dc76a92b103ae0204037805f27c609a473b81ff053e02f436d87c90e3208ec181838f03ca0c5c757419183520644046924108ea3b020c8c1a91da214e46d081910102017c76d80eb08ba4c1c06c828d05520acc15a82af1d4a39f475a8e91040a075405e86d90db618243ec87c90c2a1c8438c936f04c24afc139826f0bb20c62983d3070c254d360e58e4ea47b0b0c91e92bea60f06a476d847907f63b226cec05f08d64d5c02f871907ea4d2c73946d58a6e1b5229ac26f241106a698382b525c24c1c15982a9051a036406585350a6e075c0c880810352367498ad241086e0edc98a83fb2657101c75e53159d8e0fd475f4d9d80be36747668e9d1cee03ac2308205017a17dc36b86d90db61f5c3ec87c90c121cb439087190c2a0afc130823b0bd209bc2c8831883534c1c157853703514c1e9838612a5c74b8c92e5307832214dc34b86490ca611e423a8ec509ce079426785570b1632726fbce8b07f61aca38acddf050e0c6e138934c835306a43594191831e06340c8831b1bee0ad438a8eb49bef386c03787151d6a0e3c1c5830307224fcc727431b863637dc15a92e19d620fec3634df79bee4ad623a86129cb309b43604df7863614dc0c8818d00de079475782b5071e0e2c181839127e639226edc28f26751c56040834f1d22022c9f182af0e4609a473e8ed103fe083414e8e6700823b6c02f80eb08ba02f436c86130fb211e435693ab1d910c6e29b834f063607d415787150e47022c1578269006e11d421b47159d8a11e4309431b869e06a629b8189011a11d421b803707f63a2c157826883130fec76640b79dca133c70e406fa8b202dc06b80d5031201bc71692410c2651ca05dce1d1d7604041a7819880df02ec05b806f282e4c4c0e480d701aa017c38a81e31cbe08dc18d81a924821c8c6ed86f10fb21b6405e9311278a0d3c65292e10c0639526edc195032e04041a78e108e47035406b806f0312078c72f80b7282e4c4c0e4805f0b9a1c8c05e431b846e1c540f180bb031202dc03794172626072402f8ddb063637dc9209311278a04041a78ca50332180c3798e550f920574373943b281537de76586e11bd7118c9bc431b9bb608dc06a80d700de062438a81e31cbe02ec18d80b7282e4c4c0e480c300be02f436c87d90de21c843af92b51bd649046fb810103320d3ca2a4df79c22385c35b842a9bd73ab41a78df69bb708dc06a80d700de062438a81e31cbe505c2e68dea8e2b02ec05b806f282e4c4c0e480d701aa017c11b87151cbe000414d8e3f1c164cac0ae8ddb032a1bcc37887c90fb21b9c38293069bb701bca0b8715046e035406b81891cbe000414d8e3f1c16057418d86b31bb602ec05b93130186032402f81a328fa069c6ea936500a639640558041087201c436187d70eba18142144715846e01bc18d81891bb602ec05b94172626072402f80bd0db21f64378875f262a000438a8195002a040470a8e0b24824fda38ac0b700de505c98981c900be02f436c87d90ebe02ec18d93ad0e2a49049de801502024fde2158e16a77b1c54920831b275a02dc03794172626072402f80bd0db61f2437386d90fb21d7c05d93bd1c0a39240b1842b029e130c9fb53bda482068c05b806f282e4c4c0e4805f017a1b6c3e486e70db21f643af86d70fae1b0c05d831b034e4ef4a4184c327ee10ac6ef936525fe398a9fbc0d7019e0eac1f247158346062418d80b700de505c98981c91c8e38540d38714a75b068c05b806f282e4c4c0e48e3f1c16069c6ea936525fe396298ac6d90fb21d7c39086f1262607249d68197032a005498a834f1d5a3aec920842b1d5d4eb60e480c30192068c98a92b5275a3ab47219241034a069c7578df51bb2175c0298429087202aa9d6c34f1bee329492093218d424fda95ace551d764ad41a7826b0332004c12d53159d064ace7488dff8d423a52358c34f0bae14dc29c86b704be09842138da10d3a0db4a3b41e59c36) (ReplayFast.packedGroup 6 0x3b8a72dc2a50c2536260c8806f056e15b42b9857109860dcc14c808103aa017c05e86db0f921b9c36c87d90e421b5c3eb8769069e39ec1028261083e16c470e86090c2a489470c45b183aa02042d842b788ee11ec765420986e60a6404081d500be02f436c87d90de21c843af82b70312081e1a7829903aa020429c86b70bae109c13088d304be10e42f7801304060824103826b0d3a064c0d1836d012648246c48d9100aa02c218cd3731cb50ade18c82b69bef11ec9ab43199cc20acc18c42b79bee0dcc14c808103aa017c05e86d70fae1cb4128836f03220fec43f8deb056e182430a8ea128963932730c19107f637aa6fbc19107f637ac1548ede9bd721fc3098ede90ff11ec76f437383aa06440408373083602342398437076e37dc6e8872310fe37ac948487fa48211b443f4df780de11cc2b884c3011a10dc1db83ab006e49041b7805f1ba24f8c391826919d60a8c05e86db0f921d4c43f8df71cc239d26fbc05f1ce60f826e8c41b1bed0dce0c8806f19620dcc9f086e086e74ef415081d503220204037805f017a1b6c3e486e706e6505ca3f8e8708ee382c2b88101098613640a781651d1d0dce9de82a103aa06449d6818b06e606440ea82a10102017c05e86db0f921b9c6e88e7b80de017c73a84771c1215c408084c309b2053c0b28e7a9ba3022c150805f017a1b6c3e486e70dae1f5c396836f00de19543248dd101a203642b884c31cc213641938ea32526099c13582bd057e17d49e65293806e4a4a751c05f28663a8c706816502a1398604586db0f921c6436b87d70e5a0a8402f8e9b1cc209ac13381ff04760c5c70a4e6185420af41cd8e469ba3022c037869704ca09a413581ff041a374436b87d70e1e3984020822086e70a8404081d500be02f436d87c90e320f741b98e7726e6090418b8e1686e702041b993f7875e022c02f80bd0db61f243a9806f0b660f84261857101b209a40d4c1ff0bed062e045808100be02f40c8806f0546505413b826504d209ac0ff818b27c206a476253e18d2e374623b81f58ae21ac42b641a98db21f6435686d70fae1b34040805f1cc2377402081f48317020402f80bd0db21f6435686d70fae1b346e88041035239dc6e983af031506a602f81a89ba31b643ec86ad0dae1f5c366808100be398c6e883af007a062e0c58094a75b0a8404081d500de39ac71d8e8708ee4eb470553bd832232c41b786550c923a5476a808b27c639fc9de8421064e38749e68101062e395461a818d27e54ef674a808b27c639fc1b78ceb03aa020403783191d9611dc70e93ad8ae2040418b84c327054e5e36d87c90e323a5404593e31cfe0dbc675805f27c2080411d83171c3932c623d8cb126af0acc3094cb180de11ec2b881d50dbe367465892e109b22be47358e8f1c164d360b292f5862e4b5a970ce671d8a39a622e8ec69ccf119422f8ecc9b3b0a4c14e8e6c996301bc23d8571098607540408af91cd616c47054af9855e184a36fc47b28511ac626c858e8b63040418b93828b5f16cc57c447d9dca0a6c236808100de017c05e86db0f921b9c23e8e7d05620e3c181855d9c9e504470d447d853611b4040805f040a06a62d985f6832306a40c8841da4823b241fd8eda832306a40c880e71c9d0e562d98cb084ef0a8ca124191832206a47728ed108d202040c3806f00be09dc75a83951d220a6c2eb841d1cfa0ac41c783031c9e05c498b933d03c910760c881a91dca0e54748829b0102061c20e8ea50d56157457d441d810201bc02f82a7071e393c18181cb272d0e56040806f00be022c9f182ad1cfa09a41c7829f03fe0c0c11d871d0f221b7c9a680bc84ef06440d48ee508d2020402f81d5054202f436c87d90de21c843af8277282e3a442eb834f0d620984009819284ef06440d48ee508d202040ea805f054202f436c87d90e4239f413b8e910bae0d3c102826084ef06a473e81911dca11a404081d500be0a8405e8539083a3a9413b861d1db50c4e150837b0bf6090213bc08b054202f436d87c90e321b5c3eb872d1b420b0c9b7839504d6099c0ff820d0bee08ec73385b10b5e0c4c13b9208883b022c36c87d90d5a1b5c3eb86cd0352020402f82a3284a09941348de304d607fc01e81f59cd2025420e818b831600620d4d459032206a46ce847d03ea1abc97041f583224ac404081d703ea06a46ce847d1d760a6c02f80bd0db61f2437386d70fae1c0c03782a5275a3ac41c78e4d06063b060b8940b1c313aa63508ede9b3b06a40c88ec125ea367407480eb1d620a9c7504d9d832206a40fa8ec125ea3aec04680d9086e0edc14692412562075c0408ea9054e4d5c6ce8e738b660fd47394ea99d521b1a97ac08d01b210dc1db924125e93b06a2c8ec0a6af3aec7568e750d563a6a760c191256202040eb81f51d823aec14d805f017a1b6c3e487190dae1f5c38181a924824d5c9d6d24100de155c1fd8ead07160e44723935b82e207ea9abcec7053601bc02f8e791d6208142d9838f0606090a760c191035211f6350847c993f0edc07a84588dab03ac76f447da4823b2c18cc3fb1dbd07d60d4924103224ac40eb808100de192432983191d7611f4a0b81f51d060ac41c7838b1d820c0c1c88e0b09ce38fc08084cf27e64e0c0c68605193d11f618c81a9011a1b5423e80d9055a10dca4586c69d53))) (q (ReplayFast.packedGroup 6 0x338622d94288c030754004808100be384c67086df19d602f436d87c90ea61b9c76f86011cf6384c0048ce100de1b7c6758571098616c470c4ce18316033406c847310fe504c73c8ecd0b6635b465185d706ea17d49d68ce11ade4e5e16682649c27002470994291db9384e0048e131dbb3aa476d4e1381b20754004808100be11d423c8ecd1db639e4763829d017a1b6c3e4875307570eac9a38e18875716b4305862b1db90026004845b08be118c22e94292521002600483ab010201bc02f8e130ae250a42618ceb07f651a2709c47706fd1ac63ec875e80130eac004845f08c6117436f929080130eac0378697001215c42b686df19d61ac47094ebd81160a8c06d4e1380de15c426183fb1cea16c470a4ddd811a10ca004c3ab08ee11ec675800907f639d2004c08103aa017c05e86d90fb21d7c39086d70fae1b34239847701b203340c583fb056e3b147098429084a175c0048ddc8757062c040805f07f63af4a4593971d6a3ab40eb806b24823abca468ceb1d7602f436c87d90ebe0eaca43548d8552183c31584131d71522e230845d0e8d4e5e75e83fb285233ac9bf92410102075402f80bd0db21f643af818b29224e5ca468208a72f1b643ec875f03160204a459396a92301ac1d5c3ab07cd523e045826528eb0b3c06d4ebd87f6062c040805f019a036422d8ebd1d6a365c75681d7248211e47578ceb1d7602f436b86d90fae1f6436686f10e421d7ca438009002a005c1d883b3033206541b0948f1d060d442eb825d08521a6ca3a548f84ee09946ec826b087e0262a43c42b084a3a0c21f82771bb13af622d83fb0316020402f81d51d7a33ac05e86d90fb21d7c9bf924128fa521ca45948d88561a84768548b8d423b44748842504ee10fc6f1548787f6017c0c58ebd08b602040ea8ceb017a51f49bf948501a60eaca4384c307d1521e22d85b10d42386aa3ec6d90fb21c8437881d501024a449cb86b728f9521673e86a11cfd51f636c87d90ebe1bc40ea845b018e03340c5808125224e5c212834f087210ec21f81971d8637940d1805701554dfe76486a11d953af60ea845b01b20334040847508f23b1473a829d017a1b5c36c87d70fb21b3437887210ebe384c21280090d6e3776743827704ca377413580989c270a7406380cd010210e421d843f1d7a377413b80571d0e4dfc05645af9cd609dc6e942098d2e162c0c58ee51caa4e5c2bc8e128323376413b8e828317516410485af032201bc0c5856d0ae21a5c3588ec6a8d71c0c0fd52a39d7632de15a806f254508260c58209196e4d5c75d846328fa1abc74c829528d551f6104818b032201bc2b8856d0b5e32dc9ab8ebb08c6505c26180810d2e0a94a3e838f060651849d7c58f09b23a1c70a829b275d51f6104818b196e4d5c75d84631cbe51aa65bc5af032201bc0c5856d0ae2082434b8cb71d76118ca3e94770d624e62a40c18f15f951f6675946aa8ef19543249473854e51b6191838ea8d716bc0c8806f031615c426182090102017ca34cead09b23844759810103a60594a29c0bd263e053a65bc18b1d7e16bc0c8806f031615c41048ead09b2104475945af8316082465b83fb0b5e4d5c3578eb08b5f0fec65b818b04120644040805f28a63aec236860128721d4c3e486db017a072c0c785af1c79514e1fd818b04123ac475fc2b50c2532de1ee819100de062c2b685710412020402f8cb706e60feca298ebb0dc2515414d9461017a3b342eb8ebea8c3061c9bb4ebf875e0a9403486970db21f643af842708720fd41248021006e163c75f851307b55156a0b8e8aa8a70a94a23c60f0c56100476e4cb7831608240c8808100be50a475d846d07f632dc30087530f921b6c05e81cb1c99180630083ab075e0624a1dc08d086d32de14f8e788c0311b403785710986017c30083e0831708240c8847708f63aec65b941303164e6674d86310c3a4c765a885ff16a9062e03780d90412064423b8cb71d5a0e3c181847b1d76116c040805f1c8e072c0b8818b282e3a1ca1d8e148317064423b8cb704123ab472381cb01b201bc1c7830308f63aec239845b0102017c73a829f031602f498e9398996f08240c8847b1d760fec7588cb70c621abc73c94418b662d3c2fa8b50996f01bc06c820903220fec758838f060611ec75d845b0102017c72681cb02e232dca0b8e8b1c3250ee14d933c996f0fec0c882091c9a072c23d8ebb08e6116c040805f1cf20a7c2d9818b0bee08147454cb3996617ec65b4cb3a6ba32caa1cc295053e39b2a17c317284b175c61a541388ee3b1a104d45904114ef603482a501b54c5671f82771b9d081e37887210ebe081a949c4631b134d5c948420983220824239808d26290dce0468437076e00ac21982a501b603d49104209832201bc1048d8906e63b3e9f08ec486e70dcc104845b069e11a422e84211d9e4d5c76f4ecf88b60dbc32a86491d9e50a470e8e7f062e0c9c61a4ecf86de19543248327279a0e9c6434e738736321a6c4c465031108261b9829903aa0644040806f00be02f436c86db0fb21f2437887210ebe1b9c1048d89040e3b1423b8e170ae2040426184d9029e05947674d8984120dcc14c808103aa017c05e86db0f921b9c0c8806f056e15c42618e6126ae39ec6c485b11c2d398603782b70ae2130c02f8ecb1c3a1364080814f02ca) (q (ReplayFast.packedGroup 6 0x3626040805f017a1b6c3e48719257a0de411d47a38102017c05e86d90fb21d7c39086f10012040c31883fb0316061c35bc07d0d4218169488e95284e1adc6538483084914d61048eca820b0024081863107f6062c040805f1d323a6c753860503aa0a8404593e3017a39b436d87c90dce14d4082806f0ae2130c26c8ea28a6b002423b81058d423a92081c3fb001202040c3806f02060ad41c78303020a14d4a0b935708f611e498b8e151bb63a1a29ac009020a3afc03782b5071e0c0c040805f08f611e473a8ec90522075c98480bd272a3a1a082ce9b08f23afa081c3fb0012062c040805f1b121e8ca0b9357268211ec23a8479270e366c7628ec91d5a3a1c05e834f0db232943ec85d10bb21a7c37887210332004c08281030a6a096a3d1c7a30f8707540e98e108f470fec6c48d950316020402f87a31d5a39c49208af905223abc74180bd0db21f6430986090de21d7c06580c50c2a4dbc135827104da376472e8055015a02a421c81a30852095c0cb47a387f636242f880090316020402f8293017a1b643ec86f10e42367c31a85bb1bd60d3c6528199080e004c082810304b609b465185910cde16d43d187df0f86191c6c8859d1b3137ae1fd8d891b2a2be4743806b080e0f9c1da8e849b3f0fec6c486091b2b062c040805f019a036423d8479270e39d4756829d017a1b5c36d87d70f921cb438c860b0c2a4dbc161826b04a6099418192bf1d0d36262f880090316020402f8e991d3636540ea924108f22be474e93571d0250646ce8ca5017a17643048ca30db218d433787d90b7616d437887a303321f7c082810325b135462fa8d6c91ef3abc2eb8d728c0b50647538ca508fb17d4653441d9d4a133c70643739ae617fc6b742098c3a2d0a0b9cceb28724b42004c06f0012505c152817308b6082420e8613256211f475d846906e511f6958818b00de01f49f08ec6883b082422d846508d60dce76d8ecd06e615b2104c45b08be118c22e8d8882e751840b98009054a505c040806f00be082420e838f060611f430980010c0a3a2a23ec08100be3a2c23e8605853602f436d87c90dce017c7608e4c883b08240b98009054a505c0c5808100be10743098e5f017a1b6c3e486e71d623aa447b441da826107423e8eb10d4201f223ecedf083b11e4763420982e600241529417031602040378209071e0c0c20e93110002367c080860508fa15c4a2a84c305364e0a20ec209001201bc152838f060605cca0b818b0102017c20e80011b3e181423e84731d163b3414d8d508d631ac405e460587ba1924329855309ce18126cfc1731c31354605e842b0d631ac436c4605810204042678d510c0a4e0a20ec3dd01021a5c324865308f615742c584e71d16386421e8101099e354412c9382841305cc00482a5282e062c040806f00be0824a238315017a1b643ec875f1d62367c20e856d06e651fc0c4842b1bd5367e00482a502e60824a238ea8841305cc00494170102017c104855d062a02f436c87d90ebe05cc2ae8009282e062c040947f083a11cc43f842b1d99157623d8eda841305cc00494170316017c1048eb102e63aa21d9c5d30b964822104c08108ea3b347588d9f275a3a2a0b9d461076600241529417010201bc34b8209071e0c0c1fd817326ae00042ae85710ada130c9d7455d8102017c748855d05364cb20b9c209001201bc152838f06060e2c1c8836f0766505c0b993571d7508261d98009054a0204037805f07f6397c05e86db0f921b9c104935711ee3ad49f08eac91ef505c0c5806f00fa15c42b68e6106e60ec41a78ca50bae3b3a1d8c4c300be3a1c26c8e0b1d1e04040b2814e80fb3b247488ee524820d3c03e8ed08413020402f83b300120a941fd8e5f017a1b643ec875f282e062c47b82091b2e3a0c75d8ead24820ec475748f78766396c004441d831602047728e91083a10ac76842098aa61a841044601887e23da1d9c009054a505c040806f00be0ecc1c5838f28c20e4418183fb286a00040b99449053602f436d87c90dce157423b8e152822391a2aec05f0ab905ce040805f0c020a6c05e86d70db61f5c3e487030dce506c0b9460180be180471f8e0b265e1c1aa1ac05f08f611e47648e151c8e058c2bc940b27e34fc40fd442b875e10aa23ec47d1d2105ce0b98e048d37359c2ac8d50887b32842ac8c9a87670fec1d981d5270e11dc75643b387f60024a0b9435062a062c040805f017a1b643ec875f28ca365c7418ead1d76490423b8eaf1d6a0ec62eb9487194a10a41d883b306a20d2434d843d241151960049417286a0c54040805f017a0fec0c5947d0d4251241a78ca50bfe328aa24ce9108ee3a1aa1ac009282e062c040805f08f611d423c938707f63ab46cd8e871d923b149d6c34f0532329405e85d10bb21a7c36c87d90de21c840cb819900260414081946504b54e1e0ea81d71d694d6e34b85790b164d6a9bfd4671c854d6e6508d6704b20df4741400980de1954324947300114c46037838b0c1e21649714e7b834e2872709d4490179338614b92be8c0338fc0b9c57926b500260048eb10012062c03786550c920754300845b19c215c42b686df0ae6384c763924109b20c9c988825302e64e1c18b860318e105ce0368e611dc61b8c0b98e550fae51aa709c46d1dbd338667092b11dca11b4234943526fd) (ReplayFast.packedGroup 6 0x24172806f056e4f842398d510bae3b12359c0eb08b60364066806f00be366c0d0803301f6041c1348dd1083649043598e751c2a37e4041831702b24c6a6e8c45b00120b9402f847d010602f436d87c90dce367c2eb8e771c2e326c6fd4d9f80be38747008c9b1cfd11f622d80d9019a017c036847d1cd6382c0428317017a4c7c9c84d9b81d6116c06c80cd00120b9402f8e2d1c7249049dc8e2f282a09dc13280851c42373413580bd008210fc9b080989b33076470e8e171b13175c7054c9b862e4e3a1bfce950b6639aa05dc00900de1a5c154837f017650a21bec6970112021c0468dcd08aa180471740bb81765164004806f0c92194c066845b08ea11ec23c81051b120fec718855d1d9a06840428e1909ce03ec2678c9b06fa36626c4c00908f6041423c845b01a60334a2c82a900de017c6a88e2d01060a640d080bd1c2a03ec08386db1bf21f240ac86e7029a362418b8e749b330dec9c14d958caa1924a3c43ab853a39aa05dc2a9001201bc34b80bb06ff38a4758808925ce06840138107075611e41bf4d7381124b9c0d08027020e0eae6b980da81775164a14800908f6041423c845b01a6033405d8299010601bc02f80bd0db61f2437383ab1b120fec718855d0342386407d81071b23133ca448dfc9b130024037805f1c5a068470a803301f6041c6fc8159029a0c0c9ef43ab8176020c14c847b020a116c02f80bd0db21f64356847908ea03346c483fb1cf20eac7664d8981060024172806f00be38b473a8ec50342081421180fb020e006401f8df88ea70c5c9ea40bb8552002403786970176505c7458e2501124b9c0d081070ea64ef46b9c0f5038d1d4e0048e25011211e41fd8d508b9b00240378e291d06062e044818a817750a405d82a9019a11d423d84790b9a354423e8105053a0eae042845b0552017c05e86db0f921d4c1fd83ab0ab93546004806f1c5a062c74345cd801201bc711818b1cd511f6004806f1c5e3a240c5d343034104160ec81dd1c350026a2c80088177037c07393148013002423e407d80be48f2004c009196e02ec004818b020a173415e807d069e329430183a71caa32c61cd8c8280fb02ec2e6807d278a3aec920846d1d8d23de9f387a3874605a22e6c1050176116c03e818b0caa19247589357069e39e470c8317064e30ba0b4c25302d1041605d807d0012062c32a8649020a0af435b846d08d2173404593e31d8e0e9ca219241064e3abc1cd81688d6f19543248ebb1d2a022c9f183a71caa14d61cd831f02d111f605d807d1dbe11b42348ec724823b3215ed3311d4d041605d80ff1d060414359841b08ce32c474841059ba2399a07fc45b15f102ee0c580bb01fe00045a085ff167d03fe0048cb7017701f475880bb01fe01f4004818b069e0412104c4c30ae10416652863108fa3b7a05dc0ff0f86020402f8105001202eca0b9341017a1b5c3eb872d03163a54741934107460e5c67185f5058503fe03e87c30102017c08280090176505c9a080bd0db21f6439086f128aa3ac403e818b01020d3c4658199032e004c07f81a304b609ac138826d1bfa3784732935700b2031c05440bb80fa1f0c082808100be082467580bd0dae1b6436d87d70fb21f2439686f10e3214d415e8eb1031601f4675834f194a4de405d93891cfd02ee3e180810316017c9a586b701750af603e8eb100fa39e403e87c30102017c1048ceb020a00240c582bc8d6f17fc2fd87a319490af674586311dbe0af42fd8372857b022c05e86d70fae1cb470985f7060607fc129826704d60af229ac07d041200240c585348c0b099c135936e8a6b39e43188edf0b6635446b743b180be02f436d87c90e321b5c3eb872d257e0de49e542098412002403e818b0caa1924758834f063e0e8c1298c828413041403e8e791d163ac414e808b055e09a413281d503fe09ac6c4410580fa0024750407d83161954324807d08b6117c231845d29164a449498ebf041249047578e77020a32c2104c45f08ba116c762808d086e0edc9954105864e385c081c34f062e30ba03ec0090316040c318807d0d5e4b4410483fb0012040c03e86af25a24e640b986310102061c02f8e6d020a4c0c05e410580de017c36c86db0fb21f243af8719020a3a0404582ad04d20e3c0ff9304820b490474e818b0102175c21484831ae501f600481030c620fec0c5808100de017c08286b70a6a505c18a88f703aa02f436d87c90dce181430e86a1194e01f41a783b10ae118160818535282e0c54040805f03160fec0048631020a23dc0ea80bd0db21f643af87210de2061c30245358f86040c08280090c62062c29a82091d7514d60818ceb0102017c05e86d70fae1cb408280090c62062c29a861d194e1e8e1ba82c28a6b040c675818b07f6002431881050a6a01ac35b8e7f080e3b0c1da83e5098616c470e46b7820a0024081863107f6062c3d19417062a23dc0ea86b691ef3aec7568e830c3a490447b46b78102017c05e86d90fb21d7c39086f1282e0024081863107f6062c0c38d9108ee1ada6c8cecb1d0e18741a78ca68f47041400481030c620fec0c5853508ee4e1c0c583fb0206002431881050a6a490467580d9019a020402f87a31d763abc30e8d7326de175c13582651d051e8e0c583fb02060024318853508ee036406687a304d209940ff826b290a))))) (q (q (q (ReplayFast.packedGroup 6 0x397c05d8d9d016e4904046841b001201bc0c493231c5a39d407481a1020e0ec20c4c0b7020a023403784cd034200d421b83fb08e63b72082d241001201bc23a943b006a0edc94a8e2b07ea38b205bc00905ca04140c494171b3204140c494171bb6022403781a1020e03ec01a803301764eac00482e5289a02dc02f825325223b1470b8dfb1d120564041930b00d2017c36d87c90dce053c0a684c30606091a129c1050312505c6ed808900de068408380fb006a00cc05d93ab00120b9418c944d016e017c036808507ce094c05e845b0dc2119c23484211c023b940ac857109b20e9c72a817d0736272a129c00905ca505c1f3806900be01b436d87c90dce094c2eb8e871be24e440ac8303029e130c123c24701b20f92129c6d70fae1b0c02f8e01007e0afa0c4ce5f017604146758189011201bc0d081072756399c0828ceb017602dc0c48089275601bc0d0803301f6041c23e86550c920c9c00482e5083a094412982bd08d2108435b4253a7820214044806f0342041c07d93ab00be02f436b86db0fae1f2436186e71b3e1814129944f1c1237bc15fc15900e1094e042805f017a1b6c3e487190dae1f5c39686cd04d6002417282bf257a17cc12985f70482107c0038201062e0264703827f1b95181602f8e0d1be6326c736441d811201bc0d08035004e35446f54189801238e46ed8e271c5e388c04284691bfa03a4045800905ca017c05e86db0f921c6470183171c2608ec2f981ff0c0902de08280bb00120b9405b941727560c646cc8ddb07ba1b840c4944d00be021405e86d70fae1c0c00482e507ce022403781a1020e4b9c0d18e3b0bae4ecc72a839b03e50f9e6c48e1c86333a7474085d71d4d02de72f80bb020a33ac1f393ab07ba1b8405b83fb03123b7c73c808527ee354205bc10519d602ec1f38089275601bc0d0803301f6041c23e83dd0dc2017c36a80bd0db61f243738e5b020a02ec67583e70daa022403781a101f64eac1ee86e1063210749e0826b016d1b56329864907ba139c0428ed51c2e3b449b984cf123902de02f80b7257a4dbc2d9935d06e2384a20ece9d2866383420e808527050c661f38089275601bc0d0803301f6041c23e83dd0dc2017c6f392b30daa020c18c447d81b209a46e843e787ba1b840048e391c5e388c6fe85b3010a002471380e900be0c2c709410588fa4d5c72f80bb08fa3a14082808900de4eac0d081070c260abc07d8d9d00be37e42b884c307ce39ac7048def1cee020c0ac814f0dd21ed436e87a3017938ce18b81528f47195432483270176002417284210f4537e605d847d1d0a0414044806f275606840838613055e367402f83e71cd6513c7048def1cfa020c0ac938525710f9e05d847d1d0a0414044806f275606840138107006a36741f383b19c2a39846fc41059b3a00240378e271c5e38b471180e9020a15c426c8e031c6607649a6410580122be471280851c4e03a40828e351c8a0ec2299c53324113a1623e935708fa133472f80bb2756022403781a1020e367430982af1bce399e73b8e171bf6398618b815925ad397e0ec81cf1c09379e1d78465010a3674044806f0342041c07d805f017a1b5c36c86db0fae1f643e486c30d5a1b9c38c86b31bce396e7048def270252226f3c08900de068408380fb00be081400c803f1bce0c5c95f46b3811201bc0d081071be2382c3598e6a9bfb073c70f44cd80120fec718447d817601bc02f80cd01a6036422d847b08f2516408284cd034200cc07d810704d2327c23e8ec51c2a37e40428159017a1b5c36d87d70f921b0c3739345029a39d46cac303048d11f606c80cd00de13340d0803301a6365423e4c9fa8c64d04740447d81b2033403780bb099a06840198269020e03ec23d810528b2116c02f8d9d08fa020c05e86d70fae1b0c1fd94591cf238646fe86b382b24d12266c009086711e41bbce3107f638b205dc00905ca02ec1bb8ebb0866175c757924128a110ce1bb85cd05463a0a1bbc0bb00de1a5c3598377282e0a946b98ddb011a10cc21b8c9f27790dde359800900de0ddc266808d248210dc7168035034113361bb80bb19d61acc00482e500de133404481a11ae6009c01a82a31bd6396c2eb83e71d89396e7448e0b03b235426f5c3e71d953546044806f0342041c07d800905ca017c04284690bae39ac6f88e0b02b20c5c0a686e90f6a1b7405e80e71c7d1b56082808900de068408380fb00be3a547728d9f01064ac437487b50dba1b5405e44cd801201bc7168e3927c21a8471a43778d66002403784cd0d6601bc6a88571098602ec675800905ca0ddc6b982a328b237ac1fd81890bae3a2a6f5c06f27de0024172805f1c3a3a5473f8e55062e50c21bbc3dd0dc2002402f8e391c4638bc6ed85b3075e50541f08e210eae08041bb4d518d6600240378d51099b023421b8035076e4a542664d5181760f7467586b300120b9403786e107f635446b982a32566020c99080b7811201bc0d080fb020a387405b8e7f062e1b549c14d738d2e35ca6edc00928e1366e70593f31c7d35460048e308d671acc6a880d9019a0024172806f10fe11cc7188ecd0342175c01982691d15354605d8edd0d67036406980cd017601bc1fd8d51020a1acca0b944d1b3606840198d948e8f1a843a346b387f6354408280bb19d61aca6a8c0d9019a) (q (ReplayFast.packedGroup 6 0x7d432a8649064e040c7578e711d5a3aec70885b30bae4dea081c64903ea0954a388655064e0d3c0818e771c2e3b549b983171865040e12a81f528e20d3c32a8649064e040c0c4825901ee019c32486530ada15c4271851b00ea01340259359074a37a4528837914c509661a78189068a09646174345868a0d2e1868e08868b0c5c70a8e1d07ce0e5212cc0c701a61a5c61a841f18524bac22a4189801236c46d4942f1b8d040e0818067031109560fa94710caa192419380b7001236cc7418e891cd6382c74a806701ee0c5c234825504b211dc2b884c30b6238fc07092eb1ba909663508e9084ab3a546c98e8706fe30cc6378c7b04a70d341a385390d3a0eca0fac6550c920c9c0048697055207d41728e291c5e36ac7118e251c0638c403380f7062e094c23c80db010e09541be42539c46380c18b82e50bb217446c686490ca61b7c71684e71c6a133c6168c650d3e0d141a5853283eb1a5c129825900d60f7423c81f50552195432483270d2e040c07b80db010e11541bb8eaf0d8e3ac43008dd886ef0d3c45288cb11a6230c0f2841f062e39da12cc6550c920c9c05b93130ca61b7c27382591d5e39c47568eb51c22133c29b830f18c9096636f9429069e194c32484e708b64d4434b858b06ee079412c81011cee3b1476881590ea50dde617843d1cfa0c5c70d425988b614dc0f28e7d1c9e1574080831701de30c405e86d90db61f643e486f10dce064c0f5814c820719543248327001236c46d48db7242e040a129c2a90caa192419380090d2e36cc7418e891cd6382c03380f7062e094c23c80db010e22e4459825588aa107c45542539c16192432986df1d0e139c74884cf0a6e3192123ceb51c861a5c2c58eb10af2359a0b9cee50d2e05ca0c4c0f7254105ce2c58edf069e1a8465085791ca9056676680ef1c91041675880ef1c8502ee0048dad01de36fa05bc0b705320a5c73840b787563a0a037ceb11d5a0fe475c400980de02dc082800905620e2c1c78391060602ec0ac937702e611cc6b94159817600240c480b6817702dc004806f05620e2c1d480bb016e002403782b1071e0c0c1c58391282e35cc123817308f6000205dd3770209002605b806f0176023400481a1006a10dc06c847307160e3c1c8830302e5002600480bb24820dda05dc0b700de056404481a100664cfc05b80bb0002091e082800905ca4e842eb93a2817702dc05d8cb682e7022403781a101f64b9c0d1810502e64fcc0ed8e4e82e738140e88e1a82b302ec08280b3017202dc004806f00be388c713815901164b0c156826904d60e2c1c781ff253105660048105016602e405b806f1bb6389415a838b071e0e44181807d0c2a10cc3074105816e0564a2c810502e6062612386ae82e702dc0ac9459020a01bc158838f06060e2c1c89417011a05cc97381a1076235cc0d180fb08ea366c14d800082e70564920800906ed04160ac808d00de02ec08281a1006a10dc06c845b08ea05cc0c4410582b202ec92080b70012017c7118e2d1c4e0a44082800108da16cc962886126110566a2c80b702b201bc158838b282e094c1d4841d011201bc0d080fb25ce068c05b93a5071e0c0c1c5839100120b9403686971ae64fbc9fc8d9b038e0a6c12c8255000226f44c0847b014e0b342c589b913824edc4df441d816e01bc1c5800905ca376c712828f04b20954713841d0c1e4b8c166887c883b38c470f8e030d2e1924329847b08f238d4273858b28be38b2129c0b702b201bc158838b04a60ea41d8c08900de068407d803325ce068c05b82b1071e0c0c1c58391282e01a402f8d7327de366c063845b01064bc405e83b11c09094e05b81590562505c0048e2f2626380c0b1806f016e0e3c181838b0722002402f8e1f1c62117405e86d70db61f5c3e487030dce07ec0a885730af24fa20acc0b70caa19240ac825327560afe191942c84a7039c0048e1e82b302dc03786550c920564146946c82b3056405b800905ca094c301800084a7056422d8ebf016d05660ac80b703120ab41298083010a3a22129c00905ca02ec05b815903120ab415a83190002017c05e86d70fae1b0c35985d70d5639da0c4c08900de068407d803325ce068c05b805f07160e3c134839106064fbc6cd8083017a1b5c36d87d70f921c0c37381f3029a38120acc0bb016e0dbc0048e271c5e388c0ac8469254505660048e2f010a02dc037805f017a4c2436d8ddb1c4a1f2415a871926da0e3a05dc0b700de51da05bc00900de017c05d80b71c52384404481a1275600cc01a80fb020e05647579241086e3ab406c845b08ea11cc2e68269062a3ad404181db04a602f20acc009016e3844714808900de06840838df502b203ec013803301764eac1728085031239c4a0b8e83193e175c75d82b307ca0afc02f83b101790f9622d93568763017c36d87c90dce36540a64189816e38440c482bf839a390a0c4c0bb016e3a640048e111c52022403781a1020e37d40ac93ab268a1b0c3eb86e30dae0a4404280fb00be02f40a7845b08ce130c2b88eb4816f02ec05b8189282e327c1238e5f2482023420d800900de0afc9488e2d034200d421b84730e8d0afe046806f00be13340d093ab006a03ec083843708b611cc12980bd0106382c3678e9084a7017c36d87c90dce0fec70c8d911db5091e23a93568313) (ReplayFast.packedGroup 6 0xecc12d8da11bc6069c53b8a6304a629ea1d9cee51bca14dc0d38a76857b36740048db51cda390415e806704b63a949cd8dd701c203fc06c8571098616c470640ff81164bec132409180320e9c01d80ff04de02441a6c0f306990ec630e8cec84df00246e38db31b5a175c1a78e7281ff195432483192832321c19393cc807700ec157808b04ca09ac00c8d9d03aa02041378e771d3a3924031839b01da03fc95e426f803200ec11b826e869700a40108009263109be04582af04ca09a4106828b005209ac6ce81d50102002407f826f08f6036c07983b11b6909be1d38d9d03aa020413783b101e6036c23c9351010207546ce834b0dae1f5c396860b0c2a096c72780ed28950ec60048db11b5a4c3c031839b257909be34b8e411d4a14dc2c58ea10af2337c1ba8ca0807708dc01d4197a5d6065a01dc0190caa192401d8e9d1d120d3c18f83a304de0e5c61343ab8b7e49521cace890e2a3a721a6c04b24350c6e0fc8a7b14ee1c2421093d6832f1a5c14381c3032e0d3c1a683950a6e393c18d8de2872b320c5bf839b04e2373a1a6ce411bae3a940d3853714d1065e7408dd51c7e3a440d3839b0a6e29da03ac0091b6636d46d69217069e32c201dc1971cd60d3c00c8e6d0076019c34b83a7012238f4079804b0736320c29b80751cf9096e29b88f6832f006401d80671b3a1a5c1d3809101e6012c0cb807588f615b42b8858f0a3601d20cbc0f300c607540408189069e08141a586d90fb21bc4390825b04d64d7c0d18197032604040f2434b84aa3a847268edb01da50da12ac45d017a03c40778e4083131a5c2c58e811c7e3a44745839b0a6e15e466f40918caa19241938188807736740ea8081001236c46df8db31b6a018c078845d017a1b743da874903aa00246d6839b28ba0c5c6d440198076032406a81c9003238a47178e23010a018c14e823728e238e4a0a827704ca11a47108dcd04d6011c048809901c2387a048c43f1c61006601d80d5019200240488db700320d3474140198122095475d803b1ce23abc0048db700320f7406180cf0caa19242eb83271c220d2ca2b92eb0d2e37640e181a706ff0c3c52f437d9d623abc34b8dd908aa070c21f8377834e2a021a5ce110d8e0c3c63840918076035406480090caa192412a8ceb012236f473b83271c2e0c5c1a58e89069b0d1c134434b9cee018c76a808103920d3c1028c350c0617fc121871d0f2205643fa409184aa33ac01d80d501921a5c32a8649064e0244a0a827704d2070c1a38081001236c46d48dc71b5a36bc6d28063062e11a402381a701c2297c9b1841f14b1024632a8649064e0954048834b0096487a1a5c6550c920c9c34b81c306960d3c1a685d7279a0e94643434d9cfe39546f28e1d062e069c528434b9d2a364c7358dd51c1638fc18b81a714b229441298a5e82e714dc350817284ab08dc01d4251a77e2b6a0c4c69708aa070c12a834f03120d2c18b8e791c7a09446e9434b9c0a38641288dca84ab3a2c71f8e6b1baa382c21f81a7062e2952128c1a7087e29920c8c6970b16002490b8dc31b7e36b42bc8ca0831330d4617841f18510066040803b0392035c9a894290dc233ac0c48eaf1ce23aec75693cf075e16cc708810104a2175c7418191282a397402380190d5a1f6436c8751017a4d1c07085fc84a3384432a8649064e39c406b94291d763ab42d9937a8313192401d80d728520354064865504a239dc76a93730311094601d80d7285219249a880810186035406780c90d2e1954193834b069a0944a0a827704ca09a40e1826b03fe0ddc1be8e751c1238f42d78e57075e04040d3804701c2006412a809486fb002418b92a11b510dde0048377254236c21bbd2a1001236ec6d28dad0b66069c52e434da54202421a5c0092542371a0c4c3271c2e0c5c6198c7b069e0dd42fa8e8918864e5c63e4103869e5092048c0091b660d3c0c4403b801200ec04582a304d200840148091243a36aa048c03b01160a8c134802900420024048921d1b6d024604080910076022c151826904ca09ac13b941503aa040c1a3c0f70689040e0048dbd0012371c2348db100c6040a0fac34d068e1a749044091807609dc34b86550c92194c22a81f508f611e40488e351c5a38a47178e231c62373421f83271c06139c18b84cf1895024601d81f508f211ec34b827708aa0944324865301223abc75881911d6a3ab421f85371c22139c2678d0083eb022c15182690052523c30740918102024401d808b054609941358277282a4d4497081f52852031c04582a304d20d1601482b7804201da12acda30da107d60048dbd020700246d88dbf1b5e369414e8047087e039404cd423013100ee01d80918f8637f4714403ba626002432a8649064e07d4a388255020600ec6db8eaf1ce23aec70880f70bae0c3c0484259801236dc1ee806b0d8e01dc026804b26b237a45494091801236dc0358c3518e2063452f935900ed00ee32a8649064e02dc1a7803b1cee385c76a8063040a040418b8c350d4217fc768824308ee15c438e84c30f221bac0a9403b8caa192419380b707ba0d3c0c480f700760c2c1a5403b869e22844528c2f186a108429b83e70bae108c0808e7f1dca0adc1028571098616c40a986e90dce1ed43e486b50e4a1bcc00c825b032600ec048826b034602a46f2410384aa))) (q (ReplayFast.packedGroup 6 0xe9c00c941700d200240378dbd1c924e6c1ca407588ba11a476f406f803200ec1d3806f282e01d40b9834f02b205a403480770d2e030c06385710ada163c28d807882e718c47408e951b2638fc745839b0c3a33c46728253191105a60c48173069e3a94727839b04b5056634b804d00964d640288de908ae29a4536841f14c901d600c803b074e01bca0b806926ae031c23d819680df505c0048db500ea37dc137403b80de3abc00c94171d0600ec75d85d7001236dc07b8e4300d24bac1be406f80de06a40048dbd01ee006401d8ed5282e3a240ea831526263b340ac8463017a06640b441a980c2385a0b4c0f7054a1b6436e87d90f6a1c843a4940902d250f20ccd4171d1200246de806904064cd4731419180d20adc124406f8032505c989803b032201ba0b4c0f703aa01a41c8816883230a940348347049101be0ea9417062a00246e38db308d2175c1a78ca5119e081c3ec86d9017602f201dc03b00320a9423d80910c1e18ac0378019054a00ec23d860f0c5602440c88ecd1d8a0fe4769419180320a9401d847b0c1e18ac04885f1282e4c4c08180f7074a0b4c0fa82590322066415e8e4c833303dc03492eb04a906461a7829904d606a40ea80bd0db21f64378872104be502400980070406066420f809904e6064415ece4707f2394a139ce650502378212cc09100c2019470a4191869e0a640d481d50c2a064405e86d70db21f5c3ec87690de21c8412f9409002606640c9841f03de48920fad41703ea3a2a12ac0ef01c237820d4c4651cd1064614c80f703aa01a405e86dd0f6a1d240b4d45d06060adc9ef4103801236fc6dd83f91b8900ee00c9417262601a40049387007636dc7578e831c863ad407b84670a6e040c75d83150bae24b412c8ead08561d7c3ec86d9017a03849758dd882073ad42338e43282e024475881051d5a4d6c2bc8065017a1b743da878f0ac2133c708403b8032505c01d8ed11d120d3c1398ed11c921a5c32486530122162c76685791942156c2738c9c80770064a0b803b074a040c7278e91069e0e6412d41039bfe0d3c350825b0732395201dd38700320a94a0b9313007603dc048810302d206441d282d305b209ac3158255035203bc71f8e4f069e14dc57a42559c9a3b6c7458537069e0e6464141a9817a1b643ec87210de206a47278e91069e0e6457741a98a6e06a40face8707f23a4a0d4c34f2812004c0cc419185324dfc7488e8b0a6e4d6a0b4c2a508b6184a081c6970b1601947438ec91d8e391c1a785791199024623c9356807700246d9834f0321006601d8e2300c638bc04280191c52367471382e5074e387c0e7839b01da040c04894711c72022c23480bd0dae1f5c39692bd289609ac2f981a904cd02467148e2305ca19543248091084214d2048c085012203b40e7806307360b0413581691c4a022c3954169801236ac033827127363732081c0190076389c70f80ed1c520e6c0e783a71c46018c71780851b3a19543248e351c8a02f436b86db0fae1f243968719063e0c2ca258c2711524f4430a831301b2182471c403b807639c400c8e990522018c75780811c86072c07681031d764f1405e86d70fae1cb41cf82c30c3a3ac2081ce991c8603b40e583a71ce20a440318081073e040c75a8eb11d32390c07682550dae1f5c39680910585040e04084670a6e4af44728c8319c609ac12b872b1d05024623d93c8807700ec00c8d9d03aa020432a8649074e024406480d5020639dc74e8ed51c92018c1cd80ed064e385c9e98317184e0d3c30185f51d12511416041038122030c06a80c900320e9c01d86550c920c9c081826504d205a471e8d8f1c8239547028317072e07d20b4c26b0caa192419381691b3a0754040834b073603b49e9842106320af470480610bea0b0218cce7f057b018c95e41f582d214e40fa93d2820719543248327074e367415e83191c7a38fc72a8e05062e040a18cc1690a720754040839b01da4f4c21083e700c202f436e87b50e920c642eb85d30b96364c73583170b62309c338946e8633075473f8e95062e517215ec319283250aa12dcc83190e14dc2eb8ee4812300641d3803b1b3a07540408009012236f473b8e9d1daa3924031839b01da096c1398ed1057a023c18d856d08461c243da86dd273a02f218dc45b086d0af674e8e4901da020434b8ddf038603fc0d380d914f615b4301857327b1096e74e8e4907363b541d38e89069e321c2fa86311911024600c83a70076024415e825b06360ec41cb8e551b1e38f432a8649064e38140b493d3062e14e40fac5d30b9607d461343b19b3a0e6c20e8e7f0c620ec473c441d81da0e6c0ea808100c6107423480bd0dae1f5c3818433086e108c2b6443780c6022c06c826504d64af2219c1d5010203b40318469073600242198571098616c46d444338116002406c826504d61cc220ec06301da0e6c0ea80810012371c20e856d0ae2130c21187070f921b9c70e81011c65108e2b980f30096019c9a481fa883b018c04580d910fe099413592b68637367434b81c301fe03642b685710ae6130c18d8e3d1caa510c6e780e30b62381218dc1d501020e6c076841d1ba6069c412831a883b075404080630636069c6f284690b62372a12dc0190076096c1a680091b8e0ece3508dc284b70e9c34b81c30766096c72743b38736) (q (ReplayFast.packedGroup 6 0xad491346f3861e0c6496d82408dab1b5418d46f1861e0c62377c2e106a51ba62a584ba8dcf1cf43ed46e3876a1b8626c80b68dbf0ed41ed46dd899a4bca36dc2b50c211b661819382870b08ec18183848daf11e42b546d58e360e2419e46d1861e1b3e18d92db06311b1e6f683188d6f05b403843bb87760ee432e46b580e24b5418c46b3a6ce1a8a357c3510d5b10d42be432589220f2c251431d863a193c192409980fe02622fbc0630bed1aae0318e128d3f03849b1469d80b6488a34ac04d0dc901f6148807c8c8f073497f460581065022300c5530d9d17f62dd923e80f3073403c407780d601da2ecc1cd2905174e14b87168ba3002490b45cd818a4b7a2e5c411247501c602f8070832702040c9423b80c608ea12ec08304b906560408194812b01fc04a4427810a109a1f0c06507c108fe031823e8487018c121423d80c608f2120c0630481054e0308152829f01840a7415180c205420a6c06102991096042842488530214214409780fe025a17bc66305ed12a633084a8894f198425344a58cc21292130c08304c1128e33084a28b631f443e245af8fa21e922aec7d10ef90d2e3ef834a8a731f7c3b145358fbe1bea299c7c90e7113363eb93ec89931f5c3ae447d8e9a1d1221ec74d0e6910de3a68700886b1e7c3ce44338f3e1e2a218c79f0f0110ae3cf877488471e7c3b344218f3e1bfa20ec7bd0f5d0fb63de87a687d71ef43b243e98f7a1d6a193c7eb064d0f9e3f587a887cb1fac3d043b38e961e4a1d8c74b0ed50e563c8871287131ed439d437f8f6a1c221bec7d90e210dce3f3869486a31f9434a434b8fba1a521a4c7e30d290d1e3e38646864f1f04323410581ce017c082431b80c6338218cc10100c24c0218ac06927bd0c4e33d928a85cb022c92340b1810e02c2056c08701590afe0468430857b023421a424f80d2093a125c06904950936034824c84d3022c13442638116098a132c08b04c9099e045826680f7019c03d40ab810e02aa054c087015102be04380ae833702240cd419f8112067a15bc06b07d10a6603583ea8077106c01d427781164fea139c00926e909be1de923084bf00246e3425b8012370a12cc0091b8109560048dbe84a700246de4249801236ea123c0091b71081e0048db483ff00246d941f5801236c20f2c0091b5d06a60048dac834300246d4419d8012369a0ccc0091b49065e0048daa82e700246db416980123712082d38d00e1040e0258067253d02de03583ec81230c3c96b403b8032195432482bf007501ce08182e4807700641c492af175e0a9c1c7803b258603249fd8021010a07240f1941504ee09ac03b800900e636a201dc3890076024405b801918e204140048da9061e36c205bc03b05ca00641538389071e05cc0f181c903ca14dc7278e7d1d22057c14b830f259e502a048c03b05ca00641538389071e078c34b86490ca6070c04880b7152637a40cb92cb02f213842c4869a816f00641c781e303ca14dc73e819706fd02460049217012100ee00c8389054e0e3c06481c9007602dc082c04b175e4abc03b40b780320a9c1c4838f01ae02dc3099470816f0e2434b801903860414153838f0192072401d81e301ae0e1c05b85d725a2183c2c582cd02d229a412b8a3482d319243298de9032e4b2c0b4817909c102de05b8e3e832f393c0d38de282d310f412b8bb502b315645d6410580320a9c1c781e30d2e107c0f285371c9e39f46f1830f034e115452a403b801236a46d8830f0075040e0818cb3031a4c1c550410386e617ec6b640bd8e961d8205bce7b1ba902460048dad05ca1a5c0e18da5034e2a4a039c0091b5636b490b8daf1b4a040402381a701c202540ca86cd0fae1bba01dc0091b6236cc14b85d70076371a00cc073012200640cb8067016e030c03b40b78032065c03380890d2e4b9c0d08107252e071a048c6550c920c841d180091b6e36d46d4839702d101e607e8157029901ce039941700d200640c386550c920e94190819d05ca4a9c9ef828900f2008407a807680f301cca0b80091b7a36cc03c85d71b8d01e6048806f020501ce00c80791d5e00246db819701ee019c7218e711c221954324832701121a5c3298073016e09dc151826900664a540cf81e1038e3ad41d281791d661a342c484e1061e47ec2bb8c78816f00246db819700ce03dc0398155010a390c0c38e11039a39c40b982e5016e3a0c2eb8ebb05523ac4082845d017a1b6c3e486e7061e05640a64079803201e490f8197809a022434b93da8313013c90f417380c2018c704415981f64ec494a4079830e0b9404480091b6236f46d68da9053a073c18b803b1b8e175c6d982a304d200cc94a81e1076500ee042806300120aa46df80bb08ba02f436d87c90e3200ec12181ff040a09a46d9403b8552002430586130c5611e46e285ad1b75006600c9417007651c403c815882d30c3456d41599c52387c713839b074e0acc03486550c9251ec71394171c4a3884142826d155901e601d8019282e51c40488e2d00de38c41fc8e3680df0a9497c403b80de3abc00c94171d064c4c01d80791d76175c7218e99074e18c4758861d073e33c203cc3e51c86072c74c80ed282e327c0488ead00ca02f436e87b50f1e3a0c6cb86971d624d5c23d858b1d6a14dc2bc8247194215842e885d906920d44264406f8076) (ReplayFast.packedGroup 6 0x22bc4568e4d891e49f42be8e498ef21e52048c1630121391e10086f7853e08f237ac54d09711b4e02892428c0b48d491c4429818e03143094193839e0e649774095a512093a009c34f04e202540c98005002610a204ac6f70dea1c9c3698605000e0252722c397058510a614784289c8701840ed87f49c830f1432e4e3f82120084174813e9c7b0cd456b4e3b87b201642d2488f83861da40839294901710743c447f78fee202c08e8800905f223c40f8119105d223e08b8115111d38de0349325005e036a71ac67f0cb938ce2a4858a8c7717942ab863b0c8218f4718c5db258e1a8a715c001056a182a31dc5570bca18ec70e4e298cce1a1a713c36d1c4d24b62d0859f00ba24b2713c5ef012638861a483eb0895387e175812905fd38762ab853a9c37029c1434e198746385e15c86229c2b021c045822f0511384e291868c9c230c3c8a54e0d822e3742704c6771c0f16449044e058cc2380e171837b1b75380624186209bff0b5c1d14dfd9bfa3f7c21d8fda9bfb10fc22190be9bf742d41879146925315642ad89289bf300bc1274df785ae0ea26facce30afd37ce28c88cc9be3151c6ed4def8a9e115247dc5ef11f537ae2f886a49bd3196417d48858bce22126f3c08701160b341434de58a8a144c3f24de3a0b6069c7df4de18cbe36ea6edc08d010e11526e1c2570116370c6ed81a70356417a6edcdc3010e022c7e181a51ff9376606580c9011a0e3c00c48fb8bd223ea6ebc2570bb9374e24884a49ba3123c27884a49b9f497c2524dcd887a1dda3a3c087005a00740448747037d372e2e2868e9b8f0d2435f86209b8b1eec1a44dc3810e022c0448fe721be06b48264dc1810e0a1c05f82d89b7f0f9c2ee4dbda6ce1a926ddc35f0dcd36e61a486bf0c49369e2f285eb11f5226e43d85e9113536966d28da69b6f0324065838f074936966d2906103563ffa6d3cda721c136d61808db383120ea26d8c5570a7936be87c911b034e40826d6c087011215240e14dab835a06947f847c18f821f826d4c8cf0945369e82781ad1fd136960d281a71f8d368e0d590089b43084c9924d9fa5aa05326cec2a5264d366e02b80ac9b33125425c84e109c611dc2b54d978bd217fc1a587ed1b191b9e2f482570dcd086610c821b0cb93656041828f0fe9364e0808cb09b23021423384cc9b1f43b422190ea843f080410f4d8d8cde1a926c4c479053135ce3f487ca9adb10fc21d8fc89acf188c6a8c6bf0fa533b63b887ac82cb3f440b28fb88e57219c29e46cd8d9a40d4234902c884b14dc212442984e210a238fc411080e4302366c45d0e55132602c8144885302549f29400884f107c7f7418f8bae109a04bc6f50da6025a005c4690bae0a6c072843f012e1b3438f84c9084e10a400580170f1e063c1304ceba81a0252671c43506a1338604582ad01b532de07e81011f750436086929499673cb42eb8f2299630184a294c9f8596027c143419181b2031c0c84c9d8c3a0b0a64dc4d9191311dc14c4c87839a4cb40a8463b88661fcc3c4841d0bea176c31d86a285b703d405642d585b6031416a48a98a9e22a263dc2a7071d30d690186a2986714943484c2f890a4952616c5450b1d30a62a4869894cf299c1b38c80975b0c348544b7f891e13ac2524a69891e29a2550c48f09d6156493b84a4952715649e38a7b8afe29de21a87f294d313ac9e384a50ee21fba532c64f05f9297e2a2869894b3151425c47a78cfa1e9a0a4c1070335050e0a4801f028528d62fa86a4939708bc17d49c18792128a4dec6570b3d22ce1ad88b293730d2435f86289303015c226892d876e0f6a48ec5c50d2123de32c85a4919f10ac1a848cd8cf61a32465c5570afd230e2ad85429173123c3b784a28bbf17942ef48b386ea0d5a455c22f05fd22a605381c6914b08bc18048a18cfe139a43fc2e70fb9209624a84bc8fd7168432886988fcf0d2420e85e08773195c2d0859f00ba0ee41ed47e5892a12ea3f1c2e705fd1f7e1e985a48fbb19fc19045df8bea177a3a0c7710e811f663b785590faf1e5c2be47d18cfe145c27047c98b2a00e23e3c5570a7d1f1604080850f221f0e24887870f831dc425247bd855a0e2a3adc5950eb50f9e1f387da8f6b0b1ca3a47af823a06ca3d4c2cd07511e9e2e2868a8f4b0b341d347a3a7ba1a1a3d0c2cd0c611e7e17083588f3b083413141b1810201fc1b381ef03611e4e1e4859e8f2312442a0475780c61d5c9a992cd26aa003c11e478f810a11a4266478b803e08d23c0c54f24b6036c3bec08703851c160f9870501291dd602b80aa8ed73774a1d83b724410116022806101c21dac03c8ded0d991dae0d680948ed315240e34767a06216cc81347658eca3d0c06f90048ecb039c0708ef88ec7012c0554761821a066a3afc0f70ebb014490d475b8b2600e23a9c0f700f51d4601a80b68e9b153434c43c18a9e02b21dfc3c1077e19723a5c54708a11d261dd83da8e8f05142a681c28e8b125425c473b854e0b4a39cc64b0d151cd623c92388e630b9c17d472b88c640c2392c01d24350e1614b82050106018c9aa939307091c86026921a8e3b0aa41694719855218ac16b47178722041238ac0df007a01c2389c54b0d311bee0f186fa8e2305040a4810905f51c2602e83da8e0b4dc438246e78dce0d4a380c47b0db51bfe1da80b68df7)))) (q (q (ReplayFast.packedGroup 6 0xa7404852278bea17fc6bc4d478bea17fc6a352238aae1564694521f8bea17fc6104e1d8922387428092631c51487625184d107de15f290bc579091917f624e865c8b9717f42e54eaf9a923abc69952098ab6355a902c55b1bf547c619b8b56a2e311d4318516f8a0212a28aec33912f516c62d885e28b6b0f7c2da45e38b2217fc2f15157841a16928a5c11d16fd451e21587d51c51448e2fa929ca2430f5c875c2310b4916c62d887aca1d3197c3308c0aa1cb17ec6c64a6b86ba0dac5354c8780c2321a864c5ad1e8543060f78ce2a16b0d741b58a6c97bb0d2c3e68e2897af29341b08bdc947f28fc5eb8361148142a619c8968a0bf17fc6554eaf8bfe499a754d3f50d492f6e1ae836b06c6298a51fc36706b628fa525cbdb06c2292a447c549111d004e14980129b9f19ac6e74ea18cde3aa2722c2931c8932760788c9c9b33145c6cc475188f21d4203ec0e900f906be1b081ae9d0710047414e9d9d3a3a8231dc5f50c7538f619d8e3c843f010410f48c38926230a749c1e10c1539e60f0819a9c73379440c4e2f8a9e39e2716c37924e101e6030807880ef03dc03b45cd81ea1732712c009245d388e04080851c5e490471680831c4a505c711872320be38e236cc19f006a4b9c06b943b03be0062015c02901a209a401380cf252a4c4c03381a1032e040403582490056034ca1d825308ca3a4c03481f505223abc12d85710986074c00c930f0db20e3a3cfc35d0f3d424e0f0810e9cb7145472d48858bde2212839d17122de0fd47b846418c8215023cfc08101061e7a82fc5b310c11b8e23b86e2a09f0dbc1d3504d890a15f281fc4eb094540d615c83a6a013108c3df46b7854a0932120c20b049502e6187816301fa00fc35b814d017202cc12092d300e11ade01f86eb246e4b343648241016a1ada7ffc65b06453fce100823a9fb7078c2b64fa380b2051a6e7c48f1b9d299e533835b06c229d26e7cfa309de373a7d1c4ef091e1352766c36b06da2dba6d1cecd1b4643a2781c2431e4e056c788416f8a8a12ea0b3c24302ce05bc7814f6d8cfe0ada742c3fb1d8d17f674285fc9d3703dc16c45cb9d0a3eac2e58fb09d0b3a6c7424ceb807a33aa3b1c0f30ec50266072846301313d0e33392050d4533ae06f8ceb00e1043e08792949e1705c407380708c1711cc2b646098c1203643054f098c96194432b9289054a4c92783c05701513b9627884f709fa350a76fc0510dc91bde2d986f68783030400d83c101513b762a781c69d6b3ad41fa83fb217d3b6e2a584be9dab0fbc7d44ed38922128a671cce30b053b4611a85a48e0b06b407087049d9f127c32e4ecd835a06947f9481980d6206426f4ec983b6133c0a74ec79d8e101c20691ca9d8f46bc20991b49d8b15343f24e998056006c2a28e989d87167c760c657097d3ae679f8f4507de3d02756c2911d593ad60338f1f1d630fbc7924e8387f23a0a757c55301a6033c03580670056009c3298649034250ec94a84e7099e17444874ead852e3db235dc0270036051c290813e891b1aec2464ea98bf616d2753c5fb06f23632752c65b0c9e139a751c3fd08123e2a750cea1236210548da4ea1881610348e84e9d87ea10041ff91c09d370ffc1fd840123c5366633f8d989d33151c1ed4e959f3e0fc47ca4e9380ce3a4c1034e599cb207fa749c0d300d2019c015943b1d1f00ec1294e8b9f46110c77d4e87a2420fec8914e859d0a104420991d09d0b471c20a91ca8eab1d549a9923726aa00340a74e8387e63e3a740c6570c96138a34fc0810d3d39fe0e690dc9cfb39f487281ab200539f60d681a51fd939ee33386a29cf3029c22c4e7783a6364a73ace751e0e3ba40d38f049ceb39d477781ab1e5d39d60d681a51dd9398e93684a89237044c0bd48039006398c345891b1cd539ce247927c9ce301ac73883fb080e41ca738c06b00ce3c2c1f78f08916f019c45b4e6d84921a62731c8031cc6216a735c06b00ce39a48ea84131f3939a61fd83f91f69399e33d868a9ccb04642544e638b8a121c4364e61891e128a72fc67d1169396e33d893580d61254271491b81a6033c33d856e898f01ac0338faf1e52131c7ce480390061a34401891b00d6137c33e8853107e217c1ef8e5c9237034c06788cd0add24560b38f16916f090c45b816b11d7057c78148b78486019c456cf1702b63c1a121c17102da058c81f415384864b6c0a9481981a6033c2b64803915e200a409c81323aa16ac8eb48138b5a16cc8f8480390be200c27488ad0a3a204c337857d0f2a480c35185fb0b8a2062456c80310be033c069856f0b8a034c068806b00d218448ae91c90b6647a2401c8030a3a148c2748e4911d622b445b48eb9c92033c069851d0ade13a406880691cba246c1c68dfb11d619dc1ef891491d70de4475491b819e034c28e856f1cba13a434589350749245606780d30ade01a448a891b0afa1e5490186a30b6616a48b2493586de24d41ef8e5b122924d672d89349cbb01ac03490c9061e455a72dc665100b1ab4353480389d2204c7248803100a0e941b78e5a900b200c40984e9100a0de472dd2710d5b1ab43f94e498cfa1a2a417ce4924b11fde41787f69caf0b3411a4e55845e394e47b82fa9c9f20fc3fd832b107122d603482e7064522be03388af1e4a057c7a248af82e2058c84948ad916a) (q (ReplayFast.packedGroup 6 0xcc457154298cfe0c8a971c16b0afd30fe9718c1e8fcf30fc19b87e6987f30fc5f3542781e2187414a936ea68f1454347472b8ce2124c2ad872b0d4d4cc69a393308147028c76e542598ca0cac4f754238a2a1f9253dca7b0d4d507e0ac836927194d862a6936099c71214671541b8792115aa0cc5570ab2354a0acc55702b1504e0978523097550462ab855913dd4d8e2ab9362a6f34de419a832912d1202e3c885db9016176a223c41f088d503608984e90949502e27084e308ee15b2a04c1c10386014c0a2540186522c229e8d3d10b3d4fee33c84d2976729a45d953138bd24c4a9fbc49b24254f6e9ed857c905f20bc2be415782ae15fa6dcc2bb06ca36e297fc7ed25fd48ee2398ddc980f126c32e4bf197e23004603841f24754fbe3c1853ca7db13b428389f0a7d313cc28689e0a7cf04dc11982fe8fb313fc3ec924c87d713fc1f553e58d161a4433d8528a7c7155c9efc3cb090213fc9378ed2a5ff19c42ac92fea7bb156491e53db886a1efa3dbc2bb0c450f961f287b6a7b3120c58c53d78bea19cc35153d5815a03d41d453d388e60afa3ebc3cb24990fae24883cb09020fac769841f0ede305c3eb53d180ba08d26f5c491083e13fc1f5c3cb0902128c22383eb0ee52fe61e59318974f2fe42f785e7174d2fe667d85e917252dae6f58bf916d54f3e2fa8620a79b008401b83daa7970f2c65f4db18c7a36a2687cd0f0bce17a45cb4d17892236c25decbbd0bce17a45cc4bbd9a2e17bc5de53c98b822ca29e2c3cf0b494cfe99f8bef06ca2dba9dfc50727414ee65608331158931e627f8c78a76f0cb457253b38a1633329d8cd6b0922350a9d7d3af183e13fc60553af8a16141460153ad95da0ca458853ab866e0cb456d416782ce3c0a9d1c33712d94e8650284ff13d94e766be8d5d1af60f7c2ff91d29d5f149c6a18eaf1a994e6e0338182a7334e6c27f850b27313b969cd84ff0a1627b47728d32a7374e74282939aa73b34ac27c8d42a73713b46ae539989e634ca9cbc54d025e4e5629184bb0c9a384a60bc557182d17762c885f30bb94e4633687a2a71f1434279899aa71b15642ab8c0ca713120431053878c762b4a9c2cac506ca2a9a9c0c0f505ad2fe62f78bf8a6ff144427c89f08af7031c2b445778aee469c2bd911c8aef15dc2ba9118a6f7446c8d2857923510716044808703894de64b6832b15b54dd61518262a68f0d8c9a35373867226ca9acc32d26b118ee20f863a973b148c3484b9b9736179c2f485e517394cf6030933ca6e31204285857ca6af4d5c2f485e517894db69b685e70bd22e7a9b6cbc30bde34925bcc5e90bca2de2827c2b9209d4d9e09781c69a1f2ee42f78d0ea6c7156466a5361892a145425c45bd8bf616f4310535fa4064c7a9aed2e3065a0cdc620535b88f202da9acc339135d348e2858d22a6af361c2f68bc29a47170c5ee4bc18ab24a1a5cdcb9b1a4617bc5e05353876e0af261ac7db0cde17ec2ac8c34973717ac2f68b9aa6a30da45ee534d80a602a28ddd1bb23920fd47d4534b8aae4daa9a4c33913192e361b48b8ca68f0da45c5534586f24f1a9a1c2a50c5d4d061b48a3aa67f0d8c1b48b90a5c74b8c674533580a603d40544beb8ab6155c6ae4b6997d60d945b4533196ce0d945f4532f890215f23d1c65f0f454cb6207840907fa46ba995c52118594c8e1bc8d96a2af455c13152c78bd2290676892c7263d28a62478d5488931124514836514814c861b1836b06d228ba942c54f2509455e2ca9156a5ff4bfc351531f8bfe19bc3515319892236a298ac3cb1b514c4e1b28350a56b4c1c95a43c59bba0af423a87a107894bc6978943aa6231564351530b8b2217fc2da5309a60a4bca3e4c5a70b420f5c3e45307a83e18d2982d4290c69487621a8431085619c4247855924394c0e28e867b0d1d399e2e28e669b9719ec6e54da98cc236a2980d25d07514bfe2f8862ca5f7015405852f9891e1292720c3c31c814bce2e2862c878b00dc01183c4a5e3036406382d322e13b462c885ff0bb537ae2f485e716bd2d762dd8deb0c5911261b6836716b906d61b98093086e06d2211c42308910f161e283b71da14bbe1ed85a4a5a701540555265979e302c9698cd2979f49945e752eb866e2c0a971c32918f14b8619b8b4ca5bf17fc5f552db866e2c32836d05920da069c7eb52d9811e0a2a467c8cf09514b5e2408ce29beb15646fa4d8d95a22b4c2ff8d8ca5a70ca463152d1856a18c2967c11d0f894a4e06280c725254b2e063943aa58b0cb457552bf865a2ba295bc6710ab64daa959c0d707194ac601a943aa54f035ca1d4d598a1613e46ac52a3806600d413480d928754a8606a80d7252547c68f88cf2a53f0d8c1ae8c8aa53300cc94a5267866e0ce44e35265866e0cb461d49cd86720cdc4e64c3f865a30fa85ac67306f21a925e7cbe306622f2a525d26717d11f9e1988bce8c8342d452545b18b2219bc2d84637a4ca1e422f0c6410c6e18e42f0880b0a8119063ed87e70f06190294bc6490d31086e10d820d0b414a4e1349291806e50ea91dcc012476301a945c5fb0b7a4a7293bc337199d499e1988bd0a4c711d4307525b83de06d2923c48719c548fe39c859ea3af156c8eb523d8cde17ec351523b981218ec6014d459a8a352a8ebc3df23ad35162fd8d44a4632c3c1948aeaa45f) (ReplayFast.packedGroup 6 0x197419d81ff02e6065c1a7896a990700dc0118235069a4b1c64194e5070d46a619d929d12f217fc4bd4c83806e008c2dd92c7046a51b4641918b29922e428c5ce290f96480ca088f4325024b8482f518390ca19549074c83806e16ec2a794b528d2099c93f927b0a6206dc228841b2306320ca0891a922ee0d3c87e407d9f5e45dc8c5807d22c551b62dd834d29ce4d7ca368173241d4d7e71483310f962b9ca49935f15d1539e1a694e5a4fe14c412c920ea8d351a42b654b5885a1142a34c55301aa078499281c1063a04b4a398e2928e23d0c3e5905f24064b8493852c7815a461607a94b0a3072e44a348cf3258e33ba7bdcf7b23060fd48c247e98a12029c3f494e50a9230a432885a5057a0a04a5a54e58a12395405394999bd65264a708337275e534aa60c3f31f3550de2dd94c0945350dc51454e3a86e28a469d47e9814e14242c985a505021fa42a4917129691fa62c985090b4a08bc2cf94850b76029c3f44bed9c523d0c3e58bed24064b6c98f8b0aa9a70cdca698ad30bfe2b423f4cdeb0fd252628b8d1711bb953066f5949929c253043f454999bd6518c9758b07160250449ef47e9a9c2534c714833729321f2c60b83750fd153865978c2529bf2d1457c8b20982f305c2ab85ff182953760de8184a9b72cbc27f8b4ca9b32d342408b20a823504458454d7824a484aa5fd213296e52faa51d46d29455326a648cd2a9ab03d431a54d3a91252641ba929ca9a314c408f817aa99f1984a6154cd876a1812a65c3b5296d09469708250a99331246458e0519e54dfe285937e97cf2f9c58252eba5d62b22a63d17d226e09b48b44ccb99a60dd464c4c9399260dd466554c5818a030c1c554c386ea365aa60c337275d52fe09282fca97752ec55f52cba3aa39a48f34509869a142402b92cb01ea02b422682d3054a3a3c90745fd8cfe17f2a5ecaa7066e2ab2a5dc5c1157137a66f485a0a973168432c85930b2a0bfca59c12500714b2e28494b3076e11349658d9aa96f0ba41758038a93f0f44a4f54b3a966153ca5ad4b50c6152a617694a8a8bf01a4068945ea96b4a3c34c54b38a12366ca58c4290c6152be5df84ff17555166a2c93a0a95b2efc2ab8bba8a131424140859d0c6952ae1da85caa9530bbc01c54a59e56133c7cf52e186f20dec57752df85664c92947d28f0031142605393530a112f9e19b8aca8a13015c0538509069a021c9708be707a24b7c614802b04be527c71e93a328ea2fb2a4fc13b292d4b7e5f392e125be15341a6949f294a04ec71e8deb0a16529e12c8698a93f153425a949ea94b1534a4f54a399160dec62454a18902160a5f3d2e100ae029c284834d07b600dc5f38631058e4c94a4ece8f0d314efe2ac8d549a6b488c69a4be7814e15240de83011c7a4e8ca3a8be6a7434efc9d0850d1a854b869708285293a1534097949f8d320064a0181c0a93b4b8414282c700ae029c1a683db006e4c947478699069a526e0de817aa9330cdc561435786ea0d6c35393f506ad525e70f82ff05d200e2970c27d25bf015c05385090c61417e62285ff18852fb696f8bec9973417c6564cb5997217fc65a4deba5c22b3a57cc5e71bd5142657c82850c56168432885930a112be61578af904d2035c23a80370f7a0064284c74d07b513f627e8508a92b124c2ad927ca9272b8c2ab8ae4a92315349008039024e12eaa47d3af066e51e2a46d4892915518ea318ce8a91717045855489866e521e2e08ad0a90b51e49d78337275e2cbc27f92e0a90732641e58c90a8ff029c6f7547d825a0c02a3dc65b063d3aa6450852698f30dd41ad8ea906ad318e63c8c62a8f34ecc66984ff19d14ece28293b2a8c751a4a315113872e0e6488954118aae2c1a69acd2b0ab634d24f8d41113f2156c4f853e989fe4fa2a3bc5590aae2cc271ecb111c7a25faa3ace3d12cd51ce5888aed065e25faa38c33b28df0cc44b44c8199020dec61d546d86f20dd461b546b993232a464893df195d51a6673855719d1042e9bc8ac1158a0cbc4b341098212042c32e5467965e13b459d5465a52a06fa9c6d38d159d518e6638ce727be334a9d1c339274551862ab94519a762fa468952e1a5c22c229d6c37521c93876241945097d312049d64be797d22f9c5f093e317c5320e6428c831c3a320274fce9f1371517e067945387160c72a28c5eb13714ee615482d8a75730bc9d553ad879613fc8dc53aba75a2b5a617d3ab2771273e2f58c2e8a13273c66944fd89fa13bc27e8509139113f666484fd138d27d64fa9452a17f514428390bea8bb517484049cf99ba13c44e7545d8ed610b491654598a0a14444c249e98a0a14444f449e18a0a14444f04ba18a0a13e45d04d2f8a0a13e4697545789f23322a2ac50509f234a24fac50709da27d2a29cd2f09f627a2a28cd3309f627b285fc4ed13ed42ee85f8f1f07f642eaa27c32b12fd477e20f91de9ac319bc6b051f1818a030c1c64c25a3e23092a26c64f0d19512e1da82b6a893107c6845447891e2cc25aec6670f9a1fb45ae8686a88b0a9c1c64cd58922123c66a4d678bea359c71445b58be616d2a21c0c726014fbe9f787da8d4719c4a1886a2a76b4ed4311543d818e15c2a1cc5250d1950de24884931a6550d62a684ba981f13e46075433879a12faa18d2c109a514f6322853ca85f0fcc268542b960e))) (q (ReplayFast.packedGroup 6 0x4a044dd8bbd173232e24dfc1bd07820fac1198bb724860e941d482c90a9e0dbc2988db7071e033c06b81e3297e37742c989bf172e14c42ce8b4d168a518477086e6937f164c4df8b97a956167a4dfc5bb0b3a18ac71487cb24064a044df89bb8aae343c4dd8b9706be53aa5f4c1bf24f64f0a5dbc865025a0bac5db43c18a9e0fac3c58be9099204ac11a80370b2a0f6c2cf85bb074a0dbc1e04be987d61e2c0de8bb7837e4a540ef83a48f1700cc3c54ba39aaa51246b14b9797462fa45cb43eb837a0fac34c86510b4a2ed601581c3038e0224a738107274a016c00c8ba5876e00e24dfcbbd17322eda2d8d3a10a1616c21f5c54f037a0d3c1f585cd1ca60bec3988301074a0ea4a3e8de90792165c32d864f022604dc1b782c90a6216ec31592ef071e0ed40f184e7188a26fc5de8bb717324e724dfcba5295a3abc4df86610dcd2e967148b5d0f961dbc90184a91a6a4a025ccc65f1c522f743e6876f06be2e945cc832517692ede6478ca11972477c6564b818cc23a34a3582571a9926fe6548d751a76381463a49bb991a329465184810bfe47922e6c2bd0b260edc2d243eb8a9e06f41a783a506de0fac2dd85cd0c590fae6b083c1275e0fac4df85b18a0a2c9a1f5c50b0dce13fc69d43c19ac20f045de83eb1afa32bc5df85b1183d0fae94e8bdd197226eca7643c19ac22e049b694ad0dce0f041f54b819c524a743e592032502155c60b8d0f26a22eda4dfd4af1afa32bc2d8d3b11a3635ec6b5825705c216c24ddc36906ba2e021f5cc0b17fa0fac60d45cd8a9e16842d386350b26492c16483db0b9a184a4c0c021006e4bba2e6c0d700b651921e0cca91aea0d74a72434f859a0a2a0dec087069e17341e081bd1852195401588651c66486429685650ac64c021e0c54d02761a643298655097e4f9c17f859d07a608bca6a80ac837b17341a7834d037a08ac117805507821a6432a81a904ce21940ff853104b24e84a2c89e904ae05d44df850113750f06043854f078202b40619442837b17340de86990caa0bea0dec1bd060116c620f85b08b9b0d3c4c0854d0d3219442e687df078a0d3c2a68699003219442d280570fbe53ca2e6c34f1302153434c834d074a1734a1081ff0106015430a81a90f520ea411a80ad006e082ca73843903ea3a3c0cb8063052e50ec71281cb04aa02ec22d921693030d3c1a68d61254e26042a4854f037a1ea41d283a906de03d46cd85a70b7653c4a6e8d8d275e51649d0915d06720da46cb89789b1b35846c68b4d28a21b9e9b694ad0aae51ac1af936b0c7e19bc3738d829b1b4a7471487cb240636348ae83390bfe25e24c0d2a7069e0d3430a86990ca216942d080571302006412985cd010a364c2b987a9075202b496182c90c563a3c12a80bb087207fc12f8075264a0a6ca7381a126ee01842464d93930200643248653069a364c12c939907523a3c35b83832815364e4c08253010a0064293853129a2130c0aa92dd03521ea41d48197258618ac0e580bb03fe097c03a81a10536364a953c34f00aa4a9c2a787a927a94a9e02a834f069a1a6495387a9075208d401b820b1c6648b474752a7869e1a6402a92a7078a0064a79c5cd0f5202b2953c34f0d3201541a680a7046a00cc01b820b29ce4a9c0c19408a54f19542939429074a0ea497292a71d1d1bbe1ae86eea9e305ec29854ef855a09a2a76c35f16cd52b65cf8bbb175652b49ef54df965e537c5ab54eb8cce1e8a72cd2c31cb109762eb825ca9cf00dc019929525ba035c284d43b00310f0e1e182be869f14241a7854d29ce04ec25f94e98cb60bf2a73c34f0a9a142404394e72756517ca7584bf0cae169402a94e8a9d715340978c290ca612e42749312a9d312fc326865b2402082c19154e79bd60d3ca74812f29cd53a671e850b2625539e1a7854d0a1207042a6834d036e12fc260849502f614baa72c2e10dcd2fe65df836517f15046a08833b13e14fde9fb8c8297f3346c6a18d6b0bde2fe29fbc5fd27ed0d3e284834d069e30a412a824729ca100c12c54e5848e09547198c9b29af0fbc124543d8a92163a874c0c32879417e55f85e914822d4a5dcd4d317d92ede5dc85ff176d358633190e88fd319c46b0434f8a120d34043834f0fd213a4a3c94851ca6417ca349473145304b40c047e9869e1fa428480871452394c02a94bf00560f0434c48199032485282fd27b28be535a514d3ab0fd214241a6905f0b4a169c32c864b0b2a16ec13394c31452532699282b10641530ea1487dd296b0ac499253139c7a534c8bbd3a31589417e9d5945f069e1fa4284834d010e015411a942129521654105859f0b7650a4514cdeb0a4e159c514936317da45dc5c8905f184928a629393ab1bd6534c71e8b2f14524c4c1b7831ca627534c5978c252626044c0c253138cc212945d9842b2625524e3bc8e72a8db11dc91c505f84ae322a73bc4cf1ced311627484df27313106577865f18820dec1718aad1b762c32620cc45187231045b9905f04ae12048ba52c78cbe0cc45548ad915ce2ba471ac3652985320e1738e34869f00dc3f480230a12164c2d282350b3e0d341338c83273251e424d92c7069e0e1c93f82e70cfe51649d089e90cba0cec0ff825712d50d3ea3c834f28d2460ca39546986624b862828ade869f4e641a6927f05ce49ec33f93a1036e) (q (ReplayFast.packedGroup 6 0x16842c983da97f33afc1d348178a16144440b4bb98cb2192c19047e98cce1fa2322c491094d09e62a98588841b4b8463141bd837a1914106822f05f60ba4360420d841a153413c81bd26ce20625dac59504521682163cbb50d3108360de820d0a9e375c0de82790c8a08349d5948517720b1c143941704360ab418e42c784f24eac1069485177206f4322854f058e086c1448229031233546f7421b843609a25dcc1bd0c8a153c5dc828b0b3a11625dcc54f0d324844a3f8e2f248232e43af8ea904b1083632281bd17720a1c145820d17f12ee613c88190c8a06f471a8bb9192608a40c48d9d293a3356a4293ab248232e466a8527294d38d613c85492931381e0e381c3020e1322702c05b0289375e6148bb5244133be177929499ab228432d94c299733a4c0e14ca597d64efc6b54c9398521da40e18c1b023e4b74646c0d71bba00625dcc2891772323410d86c0991b0a24045859713024ff2641c5951301301e24d83c697f30a1c1348bbf855e18c25dcc28905161694163859504d12e6633f8c068d830a2414582c704d1191632282790d8204ec93d8ca5109221d44ddc331107d1b0632289bb037a2e643604819903238f25ccc3d308b11b060de82791376191436093671c791cee2ac86ae8d831b046f5873b103345dc9d194748e7704bc2908589037e424c25d46c18e7645dc93486c08e77142c32f8bbe8d83142ca458b011c5212043ea843526c615f2322c9bb04f206f45dc88190c8a324c5cc94728c8b20649b681bd04f22ee43608c8317f226ec646853128e621d4173873124f61cec08993a90062164c12c93f717662cbc1b286610fc21dc425484a52906191424783751b76358a646cbb91376366a5fccbf924fe4e82641c81904f2334c5c8866119e6322c2f48cef06be0f9a4f4c233297d20660de827917721b0440c89e928f1206640c89e98676197c5dc92c724fe25e44bd89651c6a25aa40cc1bd04f22ee4360881916051b06614865500564f9c17e82fb10ca490c092822b03321b0400c8cb9174a488240cc279177226ec0de881913d22e6639d83cf08b11ceea2f873104560b9c9f3873a93d309e46468aac903309e45dc89bb037a20644f4927b0226324c5cc49e984f227a45dc4b9999aa50445cc876d0ef22c2c93e8b0490332ee44dd8279037a366c40c4b99894a12a424893ca93d3320c5cc48198a62071c0e181252752022412c881913d24a52641cc8d297527a606a80d703c20994309907d190627a26cdc86517db195434c4bb9937609e45dc84e90b1e52125dcc279037a2ee45f6908124420f3c9784bed977209e46b089bb26262fb499f8b2f26da2c846cd851b0b1d2fb6a69948b25522fb26cdc35108561f5c59d4bb984f226ec0de8deb1772366c5a28c25165e4cfc2ab8abf20be17a420d941b2631366e13c8bb91b3533be6778b91191617fc2c88dd69b3753846f54bb984f2358497594d3160e534c6f586670922155c5dc94bb158a2bbc1af92db05c22c2c2f48e069b2708d45eec20b28512efea448337270a2a9c56385ef17b91cee0e381c3024a2efa360c73b0d82081a6c6c50528ad35562858ace9a37016411a4d0f840e1b040cc4cb99bba0b948b84caf95920f2c5634cad87962f82652c9bb027607146568ca3194932b625f8657194612fc2d28499242532961ec94bf293d328e1e88497097d32862f785e919852efe044803884c74a641314bb3970a2eac5df8b9106ea2eca64ac5ef25ad2e960468ba4992704b40e34c8f86ea0d52646cb0d16062bbc7028ada98eb081c00c8e5903c9311605f80cb05a5307e151826498374ffc0e142e581b20b925fcd46929b52fa612b8352973331148c549bb8a92153413c89bb18362fa45cc84e90c6a16645fc8c1f27412fe62a6854928f24e6434b833b28d20b9c93f945f0ffe4fda5ccc2790a92153c2a68b9928c6537c5fc4b9993762e642dd86349733306c2a48b99188b0cec9af927f23520dd44b54b998a92153c4dd8c1b04f215348c58e2924f61f34089876f18823d0c5cc929c988317c43184c1f825a05fa5f4cc1b137615242a68279183e51e4a3e873117d1307e2a486350b7651f4398947326be462a5cccc1f1732321260fc55719264f2c8b74c1b8a9a26ec13c85490a9e50dc31a4be9a8d24e825c0c05d0b3d26ee2a7854904f206f439d89bb17022edc5f48c1b1b3a0c7260dd41528e61c744f44be990ca04b41759464976f0354a074b99977a2e625c0c2790a9e26ec2a4871d05f651f439882e904ce51cc4f4d2c7188126fe38e862c8e77531439d49bb8a9a09e42a4854f0e3a50dc316471d88521c72172c0c705a509e60de82790a920b9213cc1bd04f2153417246c1a5861b0413881fe84f306f413c82e487d7083413342e58386071c9d283a4841f196410793d084f31ea42a783eb05ca26ec9d094590a0a26fc1d4835f0cbe087415c89e9174e095c13c49bf8a1632524ddc2e509d20fac373c3a9078306240c142e58a9e0fac0de83c1045608cc5db853124860e941d4836f05ca0b245f4811305f204944df89bb0dce4c9460d8233172d1b9e298859d169a52b4a28946117021b9a4ddc22b06de08cc4dd4c1b8b3e305e3258322972f52ac1ed49bb8a6226ec5ae862d0ede17c4309929d246a4f242c98793095126ee2dd859d0c5638a494e87cb2406) (ReplayFast.packedGroup 6 0x107c2f385db0a7537e6049844a9bc716ec2008ec6804b009443c49239bc6412242ccff921b606ac82d4025924639f42dd868b0cf60324066857101960e3401280bf1bf22134421884710b221541b892049cfb16ec7248db6928306ac7fd493f9cfa3c0a49bc08701160a1a495c69102f2299434548f9928224dc49f892b0c7623e2392c0bf0e4932ce6598f1a9eb73d6c2eb8f6a8a1f21a42878257108d4f560af8f409d83152c1e98ec10fbd4f4e2f3834aa1d70f6487553d185124f2e07a80aaa77f165411487dea76b0db41a553af869a05ea9d1c27d274d4e862bc81d103f54e761a68189050d4dee0258184a6ef2a2408c8a4ea6bf047450f521781e2485a72ece5d0d6e18ba9aec24f042a0bea89cc4d904dd3d567aa83ff22714d4617482faa643152c1e984b88bfb17f401c45b58b7e16d2982c05f26094c6e074931a98eb0a1463a531b81da03c47a2530580c2019479052ef83a6072c78b52d7892a4af633f84e2a4c3155c73d51c5891e19c49e3855909d650c28acc521098103ce2a4819a8097012c07945098a120edc00c47d1892a1f428a9ce6121c7123c930505d8cc2198c4cc50578a9a12fa829c5fb0cde49527f2c1ad034a3f92825c64d28f541161578268a08719841a55001a002454c2d49158a00316b42d591c49fd73fac0d581a520013fae7f581ad21c53c0e7818fca9dbf3b7c7e04f0d9fa2415c0d390689e0b41440d390629e0741940d390529dbf412c0d3905c9bf337e406d417582be05c40ba8f2691d700cc09f47178e2e151425a858e8e2f1c5c0b58edf1e0a023c3b492bd12951c5e782854511d6162c2c786e3007a3c0c0b887169e070734821904491d7151476f8f05257a023c3b488eb1e060f4c4aa4f039e1e162c21c843f1e063c32966c1df25cd422e0e7908aa58f1b640cb52bd8a420612821c3fb20853c162a2858f096a162c3718edf1e094aee1718354a533067434c4f05835a069c04787691e0a07849734f05a0a641541fd8f04a50305ac475c24311d548d604180811fcd485e14a92bb19390bc601b803505e13b7e76f91df81ee0ea2178c2f1077547760e693f10299473e041828f04da4af276fc5451dbe458e290858ea1a70c3c96345778aee4dea864c2130556093a823c04d028917de173805905f9005e00880170bed3c267848d9d0b493c0e1db93d29cbb0acc1264e199c3230e419b8bc89c330cc41968be097bb15542bf4933a96e00e409082fc924716ec724490b891e13bc8a384a491af0b9c5ee94c2917704ec93d44e18cb6193c270489d86de1ee470c489787020e8a449c54b08b122261c183a090670fb43f8481f95a2206e1968ae6901f17d433383a506de28d43f886bf2769200602e8ba48f9f119c230846f23b91d662f58b1c8dd717942f38b1e8a1f022c0438283106d132e105824e847f022c15580da81731dbc3ac400790a602e4003883910b60cb441f84e900d20c741b793c70fde1f3c941885e8173214c42d8559000e02e40aa88030a5d02e600380d3019e15bc42d8069017208fc08984cb1006227428788bb063a0dbc9e38a6911ae1fb4485873f025e49cc419818d1265143e338811309d2019c72e850f121612d490b880507f60fbc7c9450fa42e29a2265c55910b508fe98980b8820b4b5c42d40b98996216a003c0d3019e15bc735885b00ce001c0c080b9020a08fc265c81b098f4a64401423f89ee3c0a082c68d124502e603381810172203c2878f028173019c0c0806b00d213d47819299098e473c8b190d3208e432405c4007804e006c003939b0289001e4878803000e224c49180670672060c4074007921e200c06980cf0ade216c03384c7000e477c27b816321a5001e263867110b6033c0358069004e006c27a91cf22c6434c86484cb250204140d1813f0336055487e83190dd64b34379823f016a001c35a4105900219c442d84f500d2458c869806b239e132c94084c7103e05740e6833727e60014082481f90b613d48974801898e200c42d889d09ea434c444881f025e2002444c897019e009c0d1819b21fa063444451df8306206a735d31b23be4bbc41c9235065a034c067856f10b620fc332930506de35cc2dd8e6b10094c6e42d850b24694c4e033817aa60b01a418e52f1831a501a977d1df121d20060b18800a19316cc8645281a42e4a041879430a5af156440152c7861a450a953c3f52379243e487885aa533156440750b980d601a485c90a10b6642c291ad1df10ea216c401890f8ab2155c487521780d242ae186830b2155477e33d91df10e9484608e84a8a3bf20e433f91a9865a20fa45ac67f1169305e32c8c16a3173b042d24c9d852a3272840c67b210145de2a6941288934c8422451718cfa50e2765cecb0002490400c516f80c24c6a3aac0610ea9444e16582c501b5424e02d924b0281420628c868ea0bf08bc1454ee180b60f6a0b7c52102dd3abe1b0834a9d5314842c44e9383de15fa746d3050c5934fe282850b1a7d396672c8d870bd6349272cc5e50bce349a6b9cd731c5138f61458289058a09a271ac97106722b226f7c55724e1183e06a80d70c1d1df6044877c88af021c04684569baf3a747c894c11f613356271946d09c117f6a5485fc81e703cc0564cb98b26324e1e8859e81c7444c8be839f2235004e071801294974d745254c638b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c14fd18eae3ef42b08fb903b600a47e584cf042a03ec781c15f19611d5e0198083208a3f0a00bc757002e0f826e4d1c922dd32de1878fb88e5f3f3c2308fd2805300d491c802906063ee401980d9049e1bb61878fc080531bb423b8fd31f72116c0ed8fcf1b3e03ec10a84711f9a02148b78155018e007c372802889b33f4c26c86f188223f42376c03524711b863508fd68c8f007c90d45619b3e3f3a1d9c3f91fa9085610a828d042f00cc99242159f820a5c7e1828d006609a2048c3b31b92085410b84d71fa200dc0109239018e104404843b3806e0ada18bc1cd1f7909b61fd8fca80ef11e400182a927fa007403b40eb8722367c7de81d125da03aa12ec29b04b908fe7de8da11f9a11cc0468003047e3f1407b93bd0c563f042d98fd6847f0a3c30a8fbd2182117c6cf8065047e3efc99b80c5264e0e7c7dc8fc105860c3c397872d27264fca11fc28f0c2a3ef46d08fcd08be367c0328067047e0c5c7e184291fae16cca0b8fc0847f11cc046845f1b3e019400180db047e3f042d98fd70df60abc7e38fc30736473a11fc003047e0acc7e18fd7010609b4a134317810609b49b7429da8da05861da8fc91f9e326c2018fd0800707240018fc11f9e367c7de83b31fa6078c0f08fb91f8e3eec65b829d062e02040b0916f08fe3f9a0b0c3b31fa63ee496a8ee91f7a191c7e580d7018605540b086e51fa2008c37043b3a5aa3ba43238fcb01ae030c1d981551e061b921d9cfb91f9e11847de8d9f0c8e3f2c0018fc101ae0ecc0ef8fc7053a0c5c14c924109863f340428c868767000c7e08fbb1f9e3ef42bc84610c8e3f2c0e480d70de21bb41d982992482130c7e685370ac14b567e786471f96035c89cc4070ad63f227f3c39923b9367e0778fbc8c8f3f3c89c84c587f63ba21a2c0230dc9086610c8268842711847e7400380063f9a014c1631dd1000e061802124363ef47748fb902ba000c2628fd080073ba4073815d00063f5c7f3820b1f7e010403886c31bda084c0e481df005232dc0a740039dd2057407381c90c8e0d146cf8003000a01048b78fbf052a0a6c7e294151f85367e0ae834501ce072496a8071001a367a96acf0d00be072407383450d6a4ae47dd82a103be3f1a89cc0c30eba3f241f78fce9fcf035499244c59dd207241058fbf00823f9c7e381df03c63ef47dc8cb71fa6039c262807125aa053a7f3cfbd06de084c7dc4f0d82e23ef2323c46d08de11a47e58fd322723f321a2c3030186035412790c904163f0c7df808305363c3432383451dd13c361868fc68e37020c38d42139f8e0c341098fd71dd2039c0e494111f7e010435a80711f761b0c0f08ded1fa63f9c26184cf1e1a3f2aa08c21328223f5a109cee901ce084c7dd81e11f8e1a847e9541184164b7a109cfc7042642ac080808103920c348b7421381aa3ba405a829b05420a547e18fc71f8a084c0ef8fbd1f723eec0ae94151f7e010435a93a18606093a9adc4131f9d191e0f18fbd0c8e3f4a048d21b1dd100a61098fc3098600dc017802926b63f2c2678fd30df6024407c40eb81d605c49d052378ebe4bd238dd4171f85053638d9393246e4d54006814c82a70c347dc400f801a003c0a9540f9fae42ae236846921563f2a11ec203052e08f2048c0dd01ee3ba47de80911f820314a088fcb281e4c92a08c0f7198f331c774540f806e031c91c4091839a0a5c04853ff832248e29fec06701ee036a9f9c4cd001e08ea9f8c6ff2673101c7e44da180ca117404280ef07de0fdc6d08fc91fa23f4c3af8fc5051e430426687030e5a4fc4940848726714fc664d8fcb0da64bd61f78fc89b4302141f78fc90ebe3f141478fbd01de117c03281d1099a4bd2147c28d051e0a447e18da11f814bd67de857903a20fbc7e4875f1f8a0144077870324864a060aa9205873e07ea8e4c15f1f79436e22f8fce81db03b47de50c1839a3ee2855d2411f9942567e9909183a23ef20b2cfb902ca4bd2663c3fb1f9d2ff62f783651c41026e04d81c697c32f847c883fb23712f861f783f51f4d271617d927b00b2050248ac9c5122a0ce419a8cc6922b2f8419d8bfc89af137426b865c82ef05dc7a38163212905de0bb8914a0ff334c53e811d17dd41b6a5487dca0b70d8c1b4835d16f541262a784509ff305c40b19090938b277c4cb8337138935b66b6907688873fe483f84431f9d3fe6222843b1f993f9e0ae81509303085c4c04f6b8e4205fa786c47925be00dc05b4f03804648e207ec0fd22dd3b1e02d81469cfb2c2c19b8ad09bf7505c6ce82888c8f11bc3234dc386ce4302524d0ab1bf524a64ae8a85023229220f4c92903d207c40f58a1483d32c240f48a1e925325dc4b681ef1295246624984d0915b198c713424384864a04456491387f60fbc7ca4907880a471a481c5250a3a159a445cfa908024722012c8630b82009241ec337107921f60f781ae838b04ec0e2487b90fa222c1af887a905320a444141c58a9a0712477c8ef09de140448c48ef920613d448348e59252244a46ec0cd0196184a469c48f09de129241bc11d20d920760438089037e207441b8dc310d122fe2488117094920a641488ef11ca237445f8257011a021c04580890126405c7f3841f031a234a6d1cda31e19115e2a583d308ad21f61ae836910f923ee3418818910b23ec4428aae8bb7) (ReplayFast.packedGroup 6 0x840198140875b24a41d68117023a26821d6c9e7022a30121cad43b08a509d68818ffb04ea44121c2c43b08821aba18bc4670849053612b814c85a71d6c11785a4858708bca4b405380a602aa157c3bf056d053e117814f055723dc17f42a9949630fa0cac5010f45025e02480e1034e025c0ca42a38eb6168a14ed4b705fd0a562d1865905fd0a3e1ea8eda84db17dc398426180b2013c0c0424d8cbe371211ec3b72875085e2f59314842b120c6e34213822e1f02104c035004604fa0eec1dd022e046452641dd950e0454604418f9a9e15646b2417782ee425c0b18f4882ef05c40af8f2882eb193432d832082cb0f7c2dc416197c2101c7cd40018e0200020aec17502ed054e24a9320829f0f441ec84b7292d05362f285dc81f7095c171837b06be0d4a07cc11f115103b612b917881d7078c2b740dd845a04f417f40918cb2192c18f401188c20774266400f889a4d4a006c3ad031d000e006801101f2000c0a68fc08007003c00180fb1f720c3c0088fcf001a3ba47de815d01ba1ad402180411f923efc2ce8216805313d42808cc8802305847e58011005211dc84a402980523f3c0b08fcb001a4fc4774402980223f3c0b08fcb001a3ba47dc81db09b100467e7800d1dd24ce40b08fcb076a05847e59239001a3ba402f801101da02447e0829102c23f2c2388fcd08ee3f4c6c8872d1f9e11e47eb861d05860e440148fc3000603ac3de8fc681d700440488fc1052203b40068ee900be05847e584711f9a11dc7e98d910e5a3f3c23c8fd70c3a3912014cfcf005205847e5801101223f04148800d1dd203b402f8003010608146ca8727080e3f241da92410e6a48e47e68fd701b2175c90b826107220dd41c28fc68053503c1098fd3002202447e0829101da003477480eb02ca3f1c0b08fcb00d600a437d40eb8e5e05847e586e3049902460068ee91f9e09b47e7809101b2003489c8ee881233f3c0a78011001a3ba41048fd308c203ac7eb8091052a093c181909124823f34042933b1f7103ae001847902a500467e2828f1f9e00447e082a5042900460758fbf1f9e00447ea800d1dd2167499c40eb9f9e3f14147806b01d6000c14e86c3248a08f47238fc31fae11e475e429d801a3ba46cf8f0d28390a3e7e58161801a331a075cfcf00223f5407581611fae05347e085b31f9649047e68469010a01ac14f800d1dd2017c0018d9f051e0a8c75e82d308ee09ec7e98fbf0082424478692b8851f367c0088fd501d605847eb814d1f8216cc7e592411f9a11a4042829f001a3ba47e18205080e3f241da856b28da0b947e9826b04ba1c9c7218fb882c318ac9dc40eb829a3f040088fd502c218ac1648fd71f9e0a7c2d98fcb000642ac0068ee900be054c92084771f9a3f4c04280ea82c305347e080111faa058438c82d71fae03642d98fcb0ad609367e48fcf001a101c7744161829a3f0416281611f9616cc3048fd6847f0e543654161829a3f047e780032482054c23b816108f23f5a0b0cfd31f9a1174042800d1dd2017c14f80ea82a701ac06d8031247105367e7814d029f3f2c00684c4829b0a9410a8fce80ef4a24992401182a600367e78011001a3f540a68fd71f9e11e491c83b5080a3f22008cfcb076600367e78d9f1f7a3ee40e6806100ee3f14147814d1fae00347e587352482008c0b08fcd24863f4c6c885790e064a02006cfbd1f72057c0a68fd71f9e3ef46d08fcd08ea3ee40078003001a130c2678fd3002202047dd8e790ed215a2008c00d1f9e367c22f8fb900c23ef40e680771f8a0a3c2668703099e3f4c261814d1fae36847e6847500060fbc7e486d3250215cc2b7400d9f7a3ee47e78d9f00ee3f14147845f001a321c1f783031f921d74062824d0dd9003603b8fc5051e3ee47e7845f1f7a07346cf8755029a3f5c6d08fcd08ea020c00680111f86053c1f082af26520fbc30687071f9208fc3698fd30af24a020a6c14d05523f2a0a6cfcf00ee3f147de8fb9039a057c1cf829d1fa615e418b870b0d72327203bcfbd0e4a3f3c6cf8fb9039a018407b80771fae118c0c4921b02be3efc01182a91f964ffc7e0830f053e05347f942a985563f3a03bcfcf1f7a000c03b82a91f9636847e6431781da4812154c47505524ff2155c3dd246e3f1497a875d018e3f2c7de8da11f9a023430e829500ce117c0328d9f00060aac35c8fb9039a0e7c3fa886f2602212a155cfbd073e327210bc4131fa9085604893248413326c37841659f7207640b24153a6b63ba207dd2951f7500a6007802f003a00c40468fcd08ca18147e540178786138a007c0291f96436c00b8fd70eae15840078fb9042a03ec7de81cd1e05005e0148fcb02a63f042d98561001e3ee410a8317002d003e2b08fb9062e3ee40a98fc1061e3ee4261821501f6003c7eb87571b91003e10481531f8200a47e582150b661aac0078fd3004e00b400180851f9a11cc87480da8413003c7e9800301b215c20a9cfbd042e003c7e982ab1f86020c10a82a51f8a03b47dc806105623f1c0ec93552652036407d801f0006082465885d902aa490c774400f8066003c7e0815305624e840078fc11f72076c0148fcb099e085407d85610e364e0a0a9c5611f8e00a47e580fb1f72054c0ed84cf042a4e0c3ab86e0801f32dc0148fcb1fa23f5c2d98fb903b6133c10a80fb0ac2)) (q (ReplayFast.packedGroup 6 0x44c09a884e81a700ac069931318521aea069c85f0a4e034c8d4883890bf217c0035077a0ee21d27ebc333107d3ad603580671d6a42ec7eb90c4a0ef1fec19c883880d3154c0344f0f8b3a0582738c3a9071938e603580671ce241e483b83f51e1d217e28b885f1c7141b63c192f081a7034c067856d00d1419e0158698a0930e3406780070e6207f663d83a483ef01ac75240b383fa02cc0fb503b87ea44927fcd27500d2393a74cc02b0b8a1a643458e990c96167a7ebc4071e413abe292939a9c23154434c43b9877222824ddc13b1fad24d6053828a90db17a470446258bd6189242fc135126901a603580690a762282424c13b29d2415a1c6c84928be0e32427c85f25061f343b7885311a6213a1c6c9bb10ea517c41f80d1019e0e34757884901a61714436861106f201a442f85fb1c2242e27aec51f1cb6001a757c0d1019e0e340358069107e3fe47578f5d08023ffe86990b09ebb01a40338f5d061e3c727fcc06b00d2019c7ff830d06163c6420090a29e3f019c7fc8f1f1e7f057c79f4fff80d20c3418590ac9d5f01a475791489fe717942f986209fdf13bc730491392263eac95391ca9fcf04d41808fe39d0a0ea27cfc13511493a160c4817a855b0ab45eb49139d0a244c7cf4ec387a6152c7614fc786d63f1a7ebc54d098138062f58e009247165410585a0835b06b44914fd59faa06ac0d390669fab000c0d290069fa732949c6833726c5216617a938c8c33186430f918e835b21640d681a51fc53f4635091a4808b4364898903b008a42127e7cd7f0a0a35027e6c093000511a6231846f08d247627e5c51702fd241e027921b018a4c9a1f9c3f3120d3f268e091d107de478a7e3d211023a32c27e2d0e90b193f0e03f80851fdd3f06040933c9f7f2a5c2ad8a8e9f7b06343954fbb81920e2a740c3311551003621c800c8bfb19fc2718e810ca6196c2fe4fb9810601fc04290169733480425f45fd973217f2235c08108d53ed65708b0506622cea7cdc36706c22bba6feca11144e0cc450a43b79bfa0edc7ee844521953e365ac8abf05762c4278ac10123b9161e28c85868003000400c4f0d8b2217cc2ed4f079f463b1c2d24f038cfa384a73fc44f0ee9074ea528fb4839739fc0e581d3211939fe73f908883b34bbc79781cd1e2907560ea81d3039a076487041d59e06072c0ea908e9e07422c8434ee983be1d826cfcd9f20f93abe18790b69027204c8b249a383ba258408e89a296fb3abc1b68b7c9dcf479430d91869db74b740df4ebd810601fc80a4ea98a8e18d422a80f51ced39e60f0847325624a5273bc4551e0e1142735c4ed249a02e420b4e478f2a15f2722d3210cae1f7a088c2ef0221267e4cf850d0a0e300a4cfc99f09fe2662721c51502a536166c287cc9c5b179c2124d4b9a96179c67e4dcd87160a9c9684dc9856a0e2a6e2c5e50bce2fea6dcc5f50bca371a6d0c0350046051a6cfd46d1d01005e21780169b27032ca548d92802706ac0094d95a4963b1a6c9c67f259241b26c8c49514b136163b78dd29b07360c9bb8117022a302a6c1c9ed12c604744d24d67835a38826a7c6610cc62f8a695c6610cc62b2267dccfb0bca33f268bc1030da61162687cb0f12fa0cd456a4ce19602332619b8ac68e4b1c947164cc798aa0ca45fd49359cd624d265bc4a91b9a0ac2658cdcd05ed32761ba927297af193c32a865b043129be5eb835d06d629ba5ecc50b17a129ae5358a4714d60d845ec44d18926156c2684c9b86f649c2647c4870906342a61fc123026600e23dbc5ed0f6d16de33785b6984b13b490e4be18ce24c42489c3f91225004e0ea80128d8715143614a878a8e4a5a34ac1790d29298e2a5943294974bf46874a2f859a0a12516c51725ad279603f923488d711ac73b49e185de0c8a4d0c463284d24a62f68db88f5f0dac3d748d786b6323a2dcc5b9217d233e196944e8feb016491947c1839a057c0fd47bb8a8e163a131c0c3018a4b74131810701351d5e0ef8ce08a7719347ff416182c22f841ff83f707e23e3a0b0c1610a76102c2018f988a7746bc2088f8a82c305848d842af8c96196432882ae870b12441a8931908660e1429d47559b6206523a7c41b20911cbe35f86e08e5b156440247278cf64d1a392ca771d251c6e3ed873d25751c660c68d168e174c946ce85950b411bc631a8e8d01ae31ea376c5fb24a51b862f593888d9719843e046c38a3e12ea35ec12f03091ae60c693ee8d6b0e5c3dd46258d4a494431242138cc2084a192c50506491aae28c8dca8d53497c26a45f78d0606f22eec5451d510f862a3858a82c305848e342398bca359a0edcc2525b62b4a0a8c1511b0a17fc6c341518bea17ec6c1401581be00f403886c31bda1d3c03f805f03b611ac76484cf257200540a8823907c116de2c885ff0b6d17662f793b48b7313e44f04575a7d24fb44f284fb1a5515ae04186bc8ad31e2c7d1456180b612d492581448a7b17142d042b185c20d7417b407786420c8c158807689b3513417d44c58a3e1a42230c5fb08c111e617393f684c34a6c13094a91b2511c62ba923c88cb235c39844619dce1aa21aac7ed0e7e1e1429e835488bf117c517835b1459117e1b2835f14c511061b68361170908f6239823c887f01aca6544258cc2233a006c46900190f0e7c7843f1f190ede6fe90bc8767) (q (ReplayFast.packedGroup 6 0x4cac844870b137e11d4a4e49bf8b763a321dcc5bb07722ed484287a9260e3a3406b9452877316ec31a85bb07720e944df47098cbe170455c8a211c4e2c6a1dcc683037a0ee485b85bb0e12008c63190cb0b26167c1e48037046a0dbc32f927b02262d743b790ab09521a4c5be8a188e1316ec85b87090b764302865c5c109f22cd285bc20f0d0606f42dd907687731a0c0de820f0b7618b485186d71d1a41dc2b183b89333266419d8be2a06f40dc87e81a7225d42ae3b7834b09522e9a842d32525be4d0a5f9cbf30bde2d8a66bc383063900a60148cd709de33324f4c67f19a9248e0f794a08e13167c38485a0841f083c865892313d242126e4c1df1b914216107948c9c774b4c1434923841e432c341820f0b76248c86085a12162060a491c1bd0b76149c49190c105de0b9c2d08f070423084418e94c5266e05ea108c90702f5083e8558f6d041e08442dd8cb9211200940b390c11c76167c3c090d8842316ec34181bd042242ac10790890d0616c412c8e10841f42ac34185310a5e19fc2dd87a9210a42dc173820ea1571a0c0de821121561ea42dd90d31fce43042cf85a102fe083c86cc4b7252e4212860c6592181434e2dd87a921a60b9c84286491c21434e86985a718c636540288180a1a715a40bf50ab8b761ea4855868321a6149a86ac0250b76169c2d083d90eb5434e7f390b7041e4214324864b217f167c2588698a16f169c2d084ab0ca2196485b50ab88ca248c32c90aa8c6700942dd90be842318cc10890cb9eda0ceca455089a73e1b4c2d34f6d8b8225e2108c5bb211226f410849c5a896172a4dec3d3137a4c82108c6330422422434181bd0b76432c13682e7138a490c84280351eda172a865c7a90b76432ca2586d30b95432e2d3859f041e43063259084a17f00e43ad90bd879e167a85cc1f70b2611e2855c20f0b41422631986830b7614c41e9859f0ca21c4a319d0ab079e0f5c10886832112149c0128781217216ec0c1921b031210a431950b98b76168432b8651216f192c03b50b1831218d2856c7d9166942161919085064142ae2dd90a38b3e425e32590958cb2194432b8076a1231564749508d80b20612845cd9d0745422601285bb1d8732e41e98ec30b3e165442f50878a2e054a6cfc5931b3d08460128211079e0f5c3c085bb1247530c4919428842316ec2cf86590b4e0844a615085924652d283ecd9502f541e61e585ef1b5141de31692b51d51419e1b18b68a0930dac08e86ca9237246c5344ff9866e3042738c3990afd2dee2ac81ef14f5117e22f8e7106c20db45bd4fd78cce36f27aecad1067225e2757ceaf06d20d745554f1fa6be2c9a77cc383074912fe0bd875d097d3ad64f8833927193abe561835f154d3a6606180c70ad915ee061857a9d17015c0e34e4f9d1e292a45cc1ef143512ee45c87ec897313e4288897287ab04f472743cd8a960f5425d84b9079a217a1eac54b092e041442f83d5098139c61b3845e9cbf007c0508eda9cb7041c0cf4e4f825200e271cc48f0425338e2f58ce29b270dd42ac8a7a9963123c08e8cb1094936463c0865c8dc317d4370435586c20dec6f78557031a0d525f4c54517d130fe2898d9097d3144c2c44baf87520e9463d81e31c652e96053854f03852e663b4834d02f91f8e09a87e293d304d493d443b876e058c00dc01b1d1610ec2228ef892673ec40b190d4921f15542c048bf8a9a458a45bc781064522d6142828901ea0b62457c13b29d121d607a80ae800f001c5cc45fd800e17f23fac0070fe9217e0038c3e90b7001c6c94261800e09823abc0070ead0b0e00382c2829f001c0a742a3800e0a8a14ec00705390b4e00382d29003001c400475b800e1d6a429c0072225213e00389329007001ca5c47fb800e2e923fbc00713d111e600384788f93001ca4847b5800e52da3c0c00729511d0600393008df7001c3e445b5800e1ed2266c0070f01131e00386fa8787001c92e438d800e48a20fbc00724250516003921481b7001c06d4039800e00e2082c0072401034e05780f50c61034614d84cc819f04b40e040c18a4a163a034c18d117e1d0495d4067a4f2503493d402b86be2fa2013c007026e52ca00dc3c31de9001e067838d01a6001c72f81fd1ce1001e00d80d30cfa001c7578e4e8037001c0698eaf004e006c346851f028a22dc3fd400781a6200c2a9802b071a001c17d81f720920ea2003c0d31006154c7fc80068057034c033802b1be6214a015c067109e034c01593e51cb6214a015c02b045e034c1c680d1018217146fb402b909e393c06992791cbe19f47ae806900561fda034c0d31cbe200c034800680cf131c0338104898f0414261884f01a616d428f84c68b6b130c42780d30b6a131e263885a8b6b034c348868d0c9a16d4082c10501a63a6442f838d01a203041178df690bf130c42780d3000e00ac3fb867d1c9d00ae0158c288fef034c345859d0036213c01381450fee38e2427c0d31d5e200c93a890e907f0fd48a74105820a034a2dac59d14b101ae2c885b480cf019c0ae88b7096a3c7c0358067115e3ad41f7840727a9034e06988750ff63f5c41f80d30ff6019c83b88b50a5e057241fc0d30ff621d40339077066620fc45a815d20ce15142964839891e1b2a069c87501a64e6a35dc22f1bd1034e1c683a509d2034c5d7927b116a) (ReplayFast.packedGroup 6 0x28ae85e8c268e1328ac7dd428f88ae04d414742ff8116021c05f80cb05b20a1a014c331161a0cc401442d38116021c14440298cbe00a45568e030e1100a68d48029185e0a7670a822f053a04c409082d3079e484214ec22f05fe0a7432c93c4853b08bc70a82ff053a196489042ab9ba63b4c08983c90555268e3b0905a909308bc6cd43598a361eea014c33100520d648d4884914f2268c5cc85e716012e6632f837308fa476465093ba94f3146c53c48499346212433685c10d06499470c85052409268e4d186831f3637f24d1c02923520d6428d89a314f304b45cc49a386b22124014866d2352170434181bd14f2268c3434a798a361f343b78a79064b3344662832519c929e63e5920322de4f5a4d1c50524c921261ac8029187e0f4415e8a5f0fcf0e1c00c4359866221244d18bcf0fce117c2858a791716197c1b9847d06b12f3e19887e7235200a493493b290930cc442487e70d0651e47cf91a890931f9c341850b05511f9e198866d0b821f9c4d1884908be1e8a531c81b0f4521263f389a3005219b48d485c124d221223f3d1a9185e3e7c3f3866d0b82197c3438a630f991f9e8d488a50fcd2be665d8ed3197d1f9e8d48029179e1a0c1548e1915f21f9a5e7d269179d48162f387a280530cc40144d9b85f634c632c82eb05d216941e783d700712f9628284f917fd299e27c8d30910717a42f28b6c879b0d343af828a82df115c9df83cc805305bc8d48c2f1b1a00a433685c114cd05be0b78c2e877332e41dc416f910605bc8d44883805219b48d485c1185e220c8fb8a678cbe1a1c3e6920514c71dbc70a822f1caa0bec18083c905d60ba40898131007212a41e78a6727a632ea441cc2f005219b48d485c1026a053c441845f14c5220e0a785e91346220c147414f829e38541178e1f1156328c1ec87b4805346a401485491b3630ba5f1cd2303ee1bea014c66d23521704341921300522c2434387cd0ede2f945f18b03032a17a49d58301045e2ab25f2c66d242646a43418be52756229609688a497cb1a4c2e0884897c7044c096832d17c62dfc5f252138d0607149d5428f851e0bf2908c7b505f52bbe2e385a690932c245818aad15de0d7c0ca41c5909207141e887f684ef0a2413b828aa413040c9d481c6a40b197c50a9067155948061e887b4a3ff179c55751fb8272049c3ad42cf818a0b3c5ebcbd705092e1e58188d3160927ae1b383631479268e2f485e7170d07764d181dd13d54776241844a99bf121c7f94c858bce33121acccdf06b23212401ce150b42196440151138bce31525bac5e90bce2dd286ec36706ca28c2401d3e7100542f61b3835b14a128ae1b383651455419e2f493b49c3f387c16985a50cb20372161ce1519722ed42d383d905851af629086bc89a319c426849818416260237dcd230df53f962a480c09f8701047854d238b2642f23aac0811f851406280875480bf017c95c4b838cbe348a0a7ce15029d0b4e70a82d280d719d403547f78fee04da536c05b0e2128e651c836d06be29b251ccb8306c228e2762c13b1d8922be09d88af28693eee529836d16e5309e613836114a529d65c4836d14e912be32e83bb095e3b82531d1fb0f451c2e341870a87ab032c7dd416f826a53a40b7428f8cb6298c17483d5051e1ed2773cad506ba2bf25c6d11314260db455546198c323b9a5b4d067171a2da271dc1351bc92f6e0f18c7a85b70a0416d46b98926156c35c47598bca1d622c1c1eb0b0528fe5ed8a3e945f38ec5174427812606342134edf94462aec0498b1c92833b7c7f2894121b947663848ad8831f063c2ab92088c6718cc8e8c36b06d228328e7ca1106da2aa28e4ca170bce288a319c633141d46be77481df20b7052417e4f6d81de12325b8c3a503c6139a09bc2fb060204dc3da4027804e0bfa26fc1e309bd2d6e5ad836506b62dc25adcc2706be2dca40dd05b27091c261988aee8c670db41b08b5a8b8717a458e45c18b86206c31985f70b8118ce2dd86ba8b8318cc2e0881b041e2b9c198833316163f9c7b646338c6617049e48ab916361c248d783cb0bde4c6459f51af95720db45104633a35e206c01285bb06663db46f48233045618cc01a884ea35f17048d74709881e102438451af841e2b9a7ccce3b0509206ea43820f0b82206a1acc2e304ae06341ac4f8ba1d2162a741c3d105d20f521fec3fd1efd378e6f18e831f1610147cc51a9a35251c41998adaa35351bc4b643a794960e9a854d0a9065a0ccc4b351a58f6a0f5417e50a9a1522b028c7c60f071d45be2a9858ca2cb3b4c60c516384a21a9289cc5e9155144c619b8b6a99630dac658512f85c23f1a889c36106be2832882c86522071954614404b8096071a7e7d4171f9d042608481409b8b0d745774d4b9b8a2b4a67dccfb0bd6352a6c0c05500b2071a650ca1515de06345834b8f99422abc2f38b8e9a3b34746c085e71a3d127624e89e8a1fb0f4c2cf50db8b26167a4c7ca0b0bd2263a68ec5e50bd6347286cc36d084917f61da85fc841f083c2e143b9820a0ee2869ca35263a1a92865c55b22a542de28d8182a1570354842c0c305ad3f3e99282a505092df68ff8abc8b87170c2e08b5096bb241c0c149bfa8322d2a4ccc5270b951c2e2858fce88eb499c4cc42c387aa0b0a1dcc85f02dd083e10783b90b764c1c31686350a8a)))) (q (q (ReplayFast.packedGroup 6 0x1d9436a80df01ce3ff24fac5c5044524ce499830f061642ca499cbad22891c863908300907f36cc80142238446400c6d9822286ff20fc7bc422386fe088c3988a3914560c0452d87110046058405b80d9018e2ddc6ff4223844628e44fa837f17321a44505893312f52e662e3837f24f22c7611789ea941717045ab498d941617b44c64a3983060dfe51c83a506fe32842964a3986fe296a37bc97b08762c721bfc6f70e6227ac37b837e8f8319642d0437f85f60ba432c864f0caa0dfa37bc6f7045e28e41e484e904462e641d483a5054e05ec16b8121017e2f8c5cd817b02262ec42e087c097632a8c6a6935721b22f0a5ccc22f147239244f54a398b3a1bda35cc3610d711bde11786f7074a0ea415382d7018e0a6448946f789d2088c2dd86f70d06149c72a83a926ca48845cd87c1947253aa37bc223045e3ce46c38aa31a9a149c5e183a926ca488469284830796024c812444188b2377213ad405255a0e8a111c22319821bdc13a84410d06088c29689c48def110434182230b721704296827523823ec420391e286ff16941bf86988d8f39845d8437f9c7a015c2278e7f27961d240628bd684eb110434185c6844b36cc11242238f82088c112c30102623eda111cdb30f8107ee19e86d50e6e3c6c3638f328083010479f8f4f040232cc187833d0daa1cdc7ba8f6f248a1bda020cb99067a07ec187822500820804111837d0d8a37f2112d09d2132175c84d41fb9f3601040fd87151e163fea0fdc6c50d920df41bf822503f609d25ccc53307121c1c36481fb1b7d1f065cc87c103053bce7d791e1080e46fa3e0c22f08820e940bd812107520a9c16b80bf0f822f8c5cd84e90b82199c1178b8d0f451d963b2833c8f8308bc22086830a4e0ea49b2859d24422e6c27485c1171a53aa3b2ce3f0a661c1c39b8ded0f820c64743840721cd11062208f5283f707ec6f180e10eca3c042eb8ef288833d64220852d198205744bf44419eb23ed435d8db302f6044c0c184e916b22cbc59d8441144d400e1808fbb809a3ede8ef921a9f6b3d642e34f9f94b627aa7b1c22b10013d667b18f5386022e64388805b1ca52e6617d87310caa0ea45cc89ea9e9f3d4c7ac85d71e9d3de67bc8f64856b0ad48c74f9ba2660fec89a4f799ebe0fbc7b04f77863206827b1c22f074a328665089ea9e733d8c1d44f2d9e023cb479c8fad1f423edc072846a9ec708bc2ce83a5054e0b5c06180c71ec61a245ad92e4907f20fc20383fb229920fe41f91549def403c203900a807f00fc01e80029deb3bd477d83ef1ded3d8e14c81609eb73ddc1f78f789e7f3d6c7b14de381ce07ea489cde312253a560b18e3f9c5a42ea71dcf3f217538b620383f5218938661a183890d9237f67858dbf8e2a36fa6fbc05b00ba0c026e2c413080240a26dfd00707f6400a6aec48716e9339674e8e9499b325fc27d8b3a99a30954a6b8246940b17d492949f7940a143427989f6940b281427d8d5c99834ea49cf83008c3318648f7918d0c3a478a65dc0d9018e37da651d405062a0bec71f830099431cc4173867d07024c9c1914c6d82962cea62dcb21083e2d12627c5bf16a530c612b8dbe984f19c49854441891e179422086ca979f095c5d54b999caa08bc14e82cb0d3239fc9e68e3c87830ea429283c109b12de62408d2696ef03649be4b75a7b618a25adc73105ce08ac1d28a6da96a0c8a52dce55045e28ae536830093d70ea41d28c7b054e4212421c3cb1cd51ed61ef8e6a800f001c7604501a6163302003c45707a6152c651845900aa001c9df80a9018e50ec92b44f58cd219ac66c44258cd613d43d1414f9b8a2b12014c029029e2ba21acc3970c45053e014814f2352170461789eb06b20a743848b7908490d664f58029029e17042f083590e121096a75884300524b821acc029029e17844f58c2f1086197c1178e5506020bec1e48a2b02260b743ed873d0a021414212414f8d0646a40a787b5037a210c01485c114b60d643848b7515be29e628294ea94b746a46178683037a210c117829d19060c0417d813114b51ed60148a79227227ac3848b990b821a0c3da4a79985e2e644f58843005246a42e0865f045e0a7472a830105f60f249e68113026228ac52d85e106a21e8c21594550c8a13e462b4a5b859e02ac36049eb985e053c88291a89087053c01491a90b821a0c45f89eb185e0a3c7cf8e3b16ea199c3dac7a309f23ed22f0c5e52225140661d8a57185631640c688d68553115c76087df024604cc3ad414f829e00a48d48683185e0a3c10691a9029e30bc14e80290bc2170489c94ea829f00a4341814f041a1ed40a780290b82197c1548b7506a21e8c215863d0a02316c627884309451406014814f0f6a0aa45ba850115ba210e01483cb15bd0aa62e08029029e1ed4154822f1caa0c041e481131086316c7168c4e908739541e480290a02179c56e4501805217042808ade85531a0c1548e1924ca179c1e585008f6b00a48d48c2f0bc328ac4528b5a829f00a48d485c1029e29e47cf81c516ea1ed42858a5b189e2ddc6368c31083e063412b85e08f6b00a48d485c1029e29e47cf8b75026a1e8c5cc8517104a0f441ec82fd10861ed25ccc66b0d063ed253cc683055238642f3850b29d5053e01491a90d0627ac0978b5b029e4eaa4f5c7091f3e27ac5e3836b14a5) (q (ReplayFast.packedGroup 6 0xe3e1c78481090e2c7a1c7d3d9169509d613a897f0a1625da156c2ad12f509d6288850d169900160028db504e9001613a8005025a4ea21a1c731071d09d600283b704ea15241d483a5054e0d0c1178f8b05ad0d0e88182fa84eb00141d88275038a14a213ac3b7000a28a41a1868d287a192432782fd027615d4907815d04e90f1e866871f1e4d0d0e00283c70686153c1e78ddb0fed0d0e1e38005115e0d0c6fb8b9686870f1c00283430a9e16741e78ddb026d0d0e1e38df7000a0edc45783db076a28a42ce8731287a088c0ae8225219a471c1a1896912fa25dc4b9866d099e493a1e3c3c7000a26ec51485b900790f1e1db85c6807b00f41e38405080e3ec21e3cfa7081a478a1dbc00507620edc2e281c50d164f941e0c64918510ede0de8004876304b40bd43778b8a06f21a1c97f18da2bb2151d0d3263a17ec5a74295852a04f4151405d9efe0fbc7c04005800a3f9c660805c84eb159c11289f123c108961128a030906275a02ec00500ba09d417d854517d909d61bb8db7000a0d0c02e800506ee07ec2a282750746292c34c4101a17638b4080427584ea151434c824704aa00ec1f78272812f025c4b44377800a0b9c02e85450d32192410f832286333a5418c42978b82313c5ac421fa556422a0fdd36507510176002805d0e620bec1808db71d060174729409788762b72020c15d0082025a0ecceb91c76057c080ceb11e4101760028fe7052e14bc11182590202017434c822b07a212dc1e04101820200147f382970a5e087a080c2970b3a0dda04bcf371e4e3e9477e8f911f5e07ec0ec8f470a6e040404b4377800a3f9c29782230ace05744f88ef2852f0a5c48e800506ee1a2c327864b05fa12d42cf43778b8a0a5e1d88005052e171c4e2821f843e04f411590a321b60eda14bc3b1052e0014346864f05fa04f4348864b19760a64115859d06ed0ec6002822b04660ec425a83d1078349ec1db43b1800a0a5c65d82990762244a1dbcdb723490ec6119822b197616641bbc3a926ca0cf48d28105078e224c6ee434380ba08ac1e891a4867b02fc06582d6852f00141178296855b25dc4b7897d0c7625d214bc2fb05d238f414b8285055a0e8214bc2fb060204f432c87df279508fe25c8cd8844b120424389dc84474dfc4fb421fa9d212f20fdcf911dfa11147d341d383a63d94205914e83a710442018f5e839708fc10f40ed92b203962ad895a81bf3e4c76a8f9c807b47048dc84131f21002e7ab913d07f644ea002c00b000a28ac729400b800a4e7c005800504461ea412183a9074a0bf49b282ad1dd2193c01e868b0a5a16e46d1896312be254c4a685c101d900f600582fd0c9e0b7493d8223074a3ba41b783a926ca001412187a9007a037c5ed858c81bf1714296403d8a5215d43468da312c6257c4a98de11299002e111800500b20ea41d2814105a200b401a800b007a1bc41d28e49070614b41c6858c807b088c0028059028200d400585290c5a1d442e5400b8b3a171429682b702c10016112800b1bd205ec0c1822307524d941d287a92492037c1e0812103a603944f282f91b1217c40058d9d09d20dbc02c815507220bcc4898f631d1e3aa434c87490b0a1a04746830308b600f42e0800503f6072a0e9c223001618b201ec03d253a001206fc0df0a4d072e7b083f91ec900f67b48f731e963bfc79581d3052e03841878c86800b38641a18005007a1cdc6f68dc525963f84764902a83932d1c8568b2881bf088c0058e49074a2ddc75f92f280170894005404186320c3c38f90cc8037037c7b3400b8752060c005830105f60bac398865504461a6409882d1059a02a460f82e9062a0b243158db7109e044c32c865b13ea16ec30a839105e6149c1d2857301ca0e3c5bb81c90ed6055400d83b500822cac59b890b16ad006e1e383dd0035002e00583a881e70c3c0fd400b9d0a04844fa800b01cb0e940c180f30a4d002e4fa82230c563674166859d147209bc747869900164d941ee811305921e7430a839105e6006a06fd151080e456a00dcfb908a605540c185270ae6161406f8063039607643b2801b067a3bbc7a68f4508d20394246433d8eca07640318fb9067a0c3c7918f251e52119c7b6433d9f720cf452a86cd08d21f3c0d391008397114c18c830f076e2c845898dcf1629037e22981cb01be3cfc79d8ef11e62006c1bb40df9dee037c6f1870727161c52005d36504460b34164879d0c2a0bcc66b89a3060609bc7dc815507220a640c1845b0a4e15cc0058319067b018c0ec8765067a282c78b8f2f1e8a03947e0433d83b23bbc7768eeb1df603bc7e043198daa0cf41c486c90e2a404c20390188017002c79d8ef11e323cc40708f148017072c77b800b01bf4424203910a8017037c01e8de30e0e1c3499483b116b60c640d3909f214e42bc00590a496b743b48778d8f244928e6111859d024236749b2862b13ea055417981610a4e0e940798b5b01cd03ce36c81df01e61a62073c37f0ae64c1416682c90f3a0e444f28db701ce076477a87651d72282c22d83c303c628e479640e786fe039c1878e3e96b7088c16682c90f3a36749b2862b13ea05541c882f3060646bc4f2859d06fe0584031852716b615cc32486990b0a039c0ec8ef50eca3cb475c8a0b08b628e63b58468941703849744765852e0a7c7ba40e786fe) (ReplayFast.packedGroup 6 0x35345e78c988433351c6a241fb8b5616a48a141f9818a031c30841d983b20fdc2088fa083b33eb41ff91cc834f222c2098e691f39058e1b38a3a828b058c9968145237a0fdc8da41639f920fcc8dc83f92361051620183f1239505067c2919f07f6469a09bc52509b104969e88284821332041ba8379185503ce86e8a7481cf0db41b28a7c81c345b48bf8271204503468d191690bae46b2034c06902e2057c78e4069a11e058c79e404991de243449e84eb124901062fd8dbc807719bc376401584320a0a002c83f000a005401d80411b5a15241d483a507060e0460d80f501b6158c7194041800a00ec00a88bb24fe010402487a700761cc40028015008249ec1d4867f05ce08bc25c821f063e3a3c1c18381274a13346ee40418076005402087a70379010601d8731045e005401d927b024a001439880412171012629886d480770054002803b045e395470a814505f604dc1da864f01cd00ee00a800513d6399c0de401580d2195417d822f007601a432a82fb0d2e00540028df3009207ec1f58199074e07fc25c80d1248200641c193e10b15034636c8e23258e15cc1248065072206a41d281cd01c2069c36d81f904be1c0c23680d0807701a432a82fb0c92194c00281fb00764904073c3a516e24b92034c3a900d2001433f82e70e62367419140698752005400290b7002a042407983a5240e01a463d82fd0466001400a82cd012e0504083803521260e9443a82f301ae48e475f9405074a039c0e9ce9503b101a61668005002a36dc04b8145074a0dbc6f9864f0cb20be463d82430aca2dc427081d309d2167c2dd8069171a25fc0fec96f027b17bca7540f3800a00540848db7012e0e94164830105f60d0c5bb865b0c9e1594270851b0e22008c0794109963a0ea400a89eb05f6001416283a5012e296c72a8e150a36074c26f8342812f144c6164015800a0054324865505fa025c084927506260ecc53687dc8213025c00a865505f6042411780498caa0bec0fd83a70caa0bec1f581ff03f6066496381a9034e01242ce8169041e2a8c51d825714e101260cc92c7034e1a5c32882470b3e0124315825508b2097c222882b1502180c14d869e8213025c00a865505f608bc0fd8cbb0332095408083830ada096c0d48d8b258d040634b80190a12110204bc0150caa0bec002810103f637643248653007649042738473012e0e9a080c0150caa2c7417d403b8032094c525940500750056002801524ea19ec189810124f609b417383b3021229b45dc4101802a0c64080412983fa0ea2080c015000a49d41898f9e802b0014232801480830cf41d440158752010400a8db72482040418082fd26ca074c229410182020b3400a8041266a04a492084530b3a1442094c0411b6e0bec32c81d30b49040602080150202490409483b5247208bc65d412983f6114a080c5c71b6e0bec32c81d30b3d01061d48db7027a001402082fd0cb6193c080809796e20f0a020c097027a00546db8295059a04a402c93650d6e0b241c882f30456213c1e791571cb6010214ac0050a620e9426f8c7a8253001417d865b0c9e139c1d28b71025104f66db85c7002a0a5409e82fc852b025c6db85c7002a2f8c09085310b9504f61758be282532ddc2b640978e2600560028465002a00141898e108083055404b40158752010400a830105fa4d94a0a82eb025208bc25c84e5248204f2094d41526ca08bc25c81291ec6139409ec5c7071e0a5c819917323b604f48f541298b8e244a00ac3a90082171c0948005052a016417c801505d204841df833d0eb6135c01e43bf800a089c30283bf09ba060a174c14114b600d425c9238802b4d9417c80590d6e0ba4090822f067a1d6c0a2865d02aa171c2e584db0b8e0e3c14b801485d314c48498160852b1adc2e3800505f636dc32d864f0cb20bac17485a31bee424c21f87fb033e0e3c0aa83a509ce1c0436691eb22be472c87d90cf053e16cc37941f78bd6357209ec5d71dbd04a602085c702520c0417e8db705d610ea094c0410b8e0ea409e81290d760cf43ad81f705f23a0c14a41f78b8e1aec19e82fb192607da00ad15f1f5640cc86791cb002a479a21dccb903ed010602083199cce0012080cb77074903ce1e1923916e1010600284650082384204bc37f02020c3c18c80f280830ea402080d703f901061d48fe7000a125416882cd1b6e21d416480db00820bf4327865916e210bc0e9882509d2167c2dd809683a737dc21f4041874a0ea416682c905a236dc06d8fe7194621d41c881e303be37740e992c30dae0bcc91c83b5003609d402041d3800a1b5c26f401b83a6006a04bc097171a1bdc33b843b0bce4e444bf467796362abc59086770bd21e8a36bc4b30d3107360e681a08dab3b142d882588d9b17045ab8b5318b64002340c8ab045e1f02288c3b50dae48e431684b981b2031c16b448d8aca158c1e1440998b62d5a1dbd12d07f6449a01ec5cb0dbe0edc01e84150812103c7c744699bae3a747518ce48027463487f91792356420c009903880bb11a402e83f5080e466a234d1951efa0fec8c94443898e18c21eec93f1cea0fd47f5800307ba069c828440d880e0fec8c04405888635b483a43dda0c60fd4832406992ca2ad45588a0d15522e340348aaa876f00f41db840b08063eaa1dbcf95082246f21d8c5c70b41))) (q (ReplayFast.packedGroup 6 0x2e6c32f8dbc895f141410c417d82ea04f4641817d0b4a52d460b4195907e16920c0c6670d0e1f3422486831bd64bac449819482eb04f40ba90970b4905d6106869f089204f42e083c91b2a4f3492584af173616c40ba818109d253aa257c7110d3e41f20bec69f1b2a0f2410685c10e2205f414f84ae82fb146c0be45b1853e199c34387cd0ede112433b87a2895f4bac37b8be68897195c8fd9056884f457456940918b4a3f3c04842f98bca17ac4ed421b8b2230c2106c8b509d21a0c1d4820d037a50f417c82cb15de1d742e683d907a2086c04387c90066207217cc8b509d2083434181bd287a04f42e08b9b084e15344c7881726fe0be433f87e507b20f4409387810eb612ba213c70b101e34fa106c3a9041a0b2c34182cd11dd093624a83d113d1083645a820d049a1a0c13a43eb8fa228b4a368d9f07a21692106c13d116a083412683eb131a1a7c38f93330ec90fae77c888a849b08342a288b509d2163a106c8b50d3e083434f88b508961c341d482b909d2170434183eb1a7e4e646cf824d0e160b442d843eb916a1a7c1d4882b1742112c3868875116a0ea44158d2f0572170421383eb049b17d41264427916a1a7c09e83a91056320c164932519ae197c1d2945525ce0f141b792b7084d263e097937b12791d969b48765031e17fc6ac498d8a162ef24afc5e5101d16c62d2875d0b6122d645a813d0d0606f44a6415f82be06a24a6c5c7108d207640e83b084370b1414485c7043504e62a68139038d24f62a69366924b38cc2a98925074920ae415851b27d6060a45ac3a90d0622d416682cb11df0b1457785c70eea23ba492c36f1ae51c5e38b85a4916b1a7c2e088b491df086c14448b58cce1a1c3e6863311261e8a457c5450b16163c28990e89127197c2e1488b892a145c33f940a90fb379424a8513041227a20c0c181257a0144a664847a182168241fc51b1b3d20ae28d817e8ecb197c7eb46e1837a171a2e6c4e90b9916c627485b10cdb36540c045cd830616c2106c5051c6904f634f8c2f041a19b409e869f0b9a211c370420d8d3e30bc33686830b9a0834370c69f0d0604f40de85cd0cda2b943b58ae915ba170437045cd8cda1a0c09e81bd0bc21a7c2e0854907520e94a1e8c29057250b463d84e90b9a1dac0e081e30eca20fc0bc85d08cdb04f434f85c10d0619b4196882b15a606f46a5876b159e2b1c561848506f62812415c32d027a1a7c2e0882b00522b4c1d2943d06de13a4891876a908f2f648fc92690a164d6241fc83f04724dca3b2c80f18e117862f0876518fd20fe4078ad2905717dc09e48258a9a16948fd918a903b16543ad80a11c791ffe8b28c088ea31ffc5b685ef17f504f609e8751103a2b7a370c6670d0e3544370481d8ea21a7c2e08a1115d22b74560836b0bce29e23a8c7510d3e1704196881d0ed62b4c3ac880e903b04f434f832d1592283c5638751103a0db43d48aa6903b0cb4282869f15a6179c2e094ea8f3b13e459147658bca17ac62944db86d60d74528444b8a0a1d9209ec751027a1ea43ce813d0d3e1f0440e844b15d62b0456e8a110bd60dac5c1444b8d062bbc1e4869f0b8219b41968687158e2b541c787cd0fa617ac29c86bf0896136c314481da76e2b3a09ec79d0d3e04f43e0cd55065a1f0209ec5c1103a0cb48e88add027a2aa240ec69f154e1a7c2e08b6b141e0db4a7547ff8bd617b45af47cf95662c542ec8a1a8b8747242e191ff1575170e2ec85c28f83142c572479d8d3e4cac85441338a8a03dc03d875d24361484099476b95d60cb456a4133826613023b2c76506d60da4518476596c20db4521471f8a161c7c51b8369148d1c7e1b6836b16cd1b1e2858c0e8cef19dc38f8e610d8d1d4634f8c2e853f363419b8be481330a7c04c46c78d8e341a38fc5ed09523984519811d16c51b1e33b85ef0d8d0916a0b82451169009e32c85930b2a009a257c5c7275205a425747118ebe52c43ae442985ca18c2069c0af0852034a0a6c97b12ca25e44be814d12d51c362828ba68e0717a4595469f8e621a7a380c4f717811bf667f809317551bde8a38fee8de725c446989728de3263c2f2898c8ddb0f2c8a946db903a211a222c0b1015e007c22246d7944e2c840498abe8dab46a4a394131824204c401c46cd9566234c558469f800a00a216dc05505b519de33b8cfd0bde2ea233bc5ed0bd62e4a1b0ca1f06c22bda32ecaab15f6419c50944ef8922511a113c4ef12e5037606e82fb044e4692277c4ef12e1194e0498d12884f2cc450d8b37162a109c57946039d022ab2288c2430ffd11062208b9f0bd62f12236c46d14fa0d8464545098856374a270c40d073e0d0a26fc51f24f110367bd840d1eb5137637e8e0c87770eec2d244db85724b6226bcd3307be3522266c55b0d6511ce7f58f05000511b61b3835b14e11116061819a888317bc2f68d2687770eec767443fa44210ee8c280a887e7083c3d143a78cbe0d443d18421085618f433483a687d7141453343bf8f4619a433584f5067627ca1d3c4a5150a34dc6678c9710fa34f20b1c4851b85039e0738b9101ce058a1a1ceb91d0e101c81d433d81b2093a18cc47b0ae10be627487450445056e0ad816b02be41020add06102b6423a174c3d924010a5e847830f220d0a5606c92b2850735342ff8d4884db26fc872818e84af) (q (ReplayFast.packedGroup 6 0x384c1d483a507020b5c07a82a317360dbc1f38eaf04d9049e0758ef91c9249e409383a507520e0416b80f505461d4c2dd83e717360dbc2748eaf055a0d2c3f087b90fda1dc4121811315e21b2c6e9863d21a62d02151c54f1835049e0758ef90a9a0ea41d2838105ae03d40e381c3024e4a52075c0eb24ea19f470983a506de05363198abb1a561f6c9018a2d054636f2075c3a90ea603ac0a18243029912d64b289791b2e25ea0a6d05d0c6605320e9c143033a38ac0ee81778bea01ca075ccbb074a49e428a80eb05320ea43a983910cfa1a0c18190950fbe26ec1218177096a074a4ddc9f113751bc6136866315a22b3456586bd23ad09b651687db26d6480c13643e78cc22be20a6c6f107ce053255dcb7d0bda179455d4af98cc62fc2579c3cf07ae1e02578cb2d16260c9459444ab8cfa0f6425583d11b212b662788b2e958733a466e8a7d19a6322c5bf876d20da339a555cd4d1ac633cc51b8d7c95172d345888b2f146e2cea542c1e9169a2c4451682231676364c57f4a818c1205448c84a7992fe2d34513870116752226855888894eb3b349a04a73823a2cba538c965154e0cd45564a678ef2525252dcef914ab0e941d4888f07024e02528cb2514322c8c35c8af094972c044b78335158d291e4ba8b07066a2b3251dc94b141e0cd450a4a3994662b2251bca6907322a8235ac3630d6928365068b0a94672c0c19a8970945f28bc5654a31a5825252517c973066a2c12516c66f0ce22cd20a7c14f06b60d8c5614a2b8ace096a514cef9014e306a509c5590ce24ccc9b54a0d92f20cd45684a0b86464aac1904a05a71e281419a84f312e52816286896c93ef25dc567833516110ece1d989f594da0c824f6c66f0ce234b24f4c67d00664c944f049dda96201ea4ebc35b06ba2fba158cc0b056232624e6c9ed1a8607ac54449c582e205ac789416da25641ac7a4816d044926ee1a08225071244ac89f8fa90d923f0a0e9c1d313e10af672082bc934719543a6499d8ace32944a782230a5e47824cdc18f007626fa477c8890b1622bc477487d8a2650f443e43598f721fb41ac49958bf61aca4c7c98f16de0d7c5ef498f86d20d745c244bb89762f82035c06b19bd1ad633785fb06921ad46de498d8bf6371a1f2c5591ce24f1a1acc5fb06b101ae1f2806a8fb312043ec495389fe123c2ac927c86b30d64872494fa3e62de46bf49258a96114248fc20f124924564ca899b129e1ae44ce490b954e0ce44b2471195622ad43888a0c834b0694a0346cd8d9a2ac408e8a0c87e7199c1f948fd86761bca477d34f1ced1e76282879c916b2acc55b909114191af690f8ad280971514097804b0d79225e7b581828fa31f4451684770a2e3f6c5ae831c9127278401c4139814204e243ad4c505b1213606d8853112d20f66e988d3166120ae4be833915a9026e2a6812f0135203e053854f1152203c0e1481d8a9e3b740e1811f25b9205e05b84771c65203e0838e049007381422c40a38256028a3ffc0c70e811fae0f08e328fcb4afc56942399c521f2c9018667146a413c11c4765a34216cc8a44583890e160a3a8c52d0f751cb62ac8a8a895f156c257471f96020cec4b74711823a361471445bd942a0cec4a544718fda1ee423885bc8e1b2b1c1968adc8e170c7494693248def20ac1d4449d806a1272363c22f10051b061178e1e858708bc161469f87a6428a342cfd31bd513c62788e388cef0b3451745fd99c22c822fbc6710e59098e13192cc8b630dac1ae8a1289eb0b7c1708ad8895f124c2ed44a386d60d744a94475966e242c595439d915e02ba192c5fb1c010a7e7e2877482eb4af4450851b1d3104f634181750d8e04f40ba8683037a2bba09ec20d0d3e0c9427a8325041a04f434f829f0bfa12ba192c20d0d3e1a0c40c8683041a128c0ba8475037a1a7c37b83c90b8253ac71487cd0b6214e43b782b9073a0c941458af9011e47722d8c7cd0fa61dbc35f83250c4618a410c8ed3191d128e0ba86830a9206f436085c718c511d634f820d0b620f2409e85c10bee11d440d84af0f4619a43429277180911d623a829f0bfa13d223ac81b0b620f2423a84a30bfb4f3428d818302fe014477080310bf917de2fb81748947128c3d1447588ea19dc34246c78a9a06f42e387ea864b1ffc19b8324848b09147e746c182563a2a0bac20d0d3e1a0c0ba88188cef1a0c48a87510bd627321d8d1f7066e1b1a0bac13d02ea0b3c106869f0b8228fc1d845cd907a21321d8c5cd09461e8c25186830d0e1f4c0ed83ed0bce33241d845cd89f22f9a2d8d131171d14063358669123d0fae6d388fc8763179c28085cc859f145c1f541818a8a366443e41758d3e0834975817517ce123c34181db053e170432f8e290f9a1dbc0c08a3f27a633220bac1750d3e083409e85c10d0628fc16786f729d612bc1d884f58a0a11d2167cc830d8219dc2d882cf09e91bde6a583370dee321467846f78bd6179466146858cbe0d2c3e68db10d0d19de64194c28b9b336c2f38cbc876320fc1d845b18cfe425227ac7750b4905d60ba820d0d3e11242e0868308ea245428286670f462dac2f385ef2691128e33586691ff213d20c0c4a3094a32b408e83cb14e505d62e0869f041a05d40c084af8d06523a0bed0950b4905d60ba836f041a1a7c22485c102fa2e6ca7584af0d0a) (ReplayFast.packedGroup 6 0x1c099887d04260e7402080030743030c3ff40038286360c55f80af00050e761f085650ac61d02001c2d10005084e003813310fa050c0208d831ac2263c109887d0286151c2e3908925310b465138093164104ce0208007131e04cc6c18143073a1d441d482d10a1616e4296807b20d205c4788439da6ae25fc59d8ad9144d04ce0038545088a0e84168813308860e7434c92970ca219540d4819914161c5a221c3d324424d949a68ec0874315141d088af0886162a222c041131e4d5c2e3869f042b2b5c5a98b591642198c10a4041800e1e9c52d8445000e45c426f927909d21e9c6f983a9215612e427283a506de0a645cd8d2b0c6615c428480410a0d142659c8b51263a475c5a1450794a213bc3654041875a28b40204445800e1e9c1d485471be642ac126c4b90ae2162a10dc513049a30fa109c44104262a7c5528a83042b16fc2fd8214842711041098003088a0544304821b0a124162109c6fd042612443298bba8427110428380930426277a283c9910427141c109421b82a24d5c6ba8d711776086c6544509831a270c64c83510a0e1422285c50b13210ce62df832483fb0ce41b481fc884b2ccc57b8b3d0d72287a008c4251672004459a450b93be050c6c180af1f9a258a244c5910bb511c62958ee50286360c5bf89cd20d10e5699993c6835f17fc2f486b28023197ca75834b08e1001e00881af000e37ac23a8395156e2d242f48488872b06bc003820f072a2d1c28586870fa60fb4599930b1691142e27c8b3288eb2b3c19c8976859f2c3c19b8ad4800f001c0d7820f0a1638a43e68475002206f42e1865f1c521f34319834b0f96480c30382cf15a617a4986926116c90b3e71487cd0cbe1c4432e85e916820b3c51146079c521f3432f860715a62d848338a428c0f1c0c38845c3802206f431981af0cbe0d2c25a842688eb06bc107850b1c521f3432f8eaf15760d2a1a4c76f0d9a188c2f48474800f00440038527069206f40d7850b041e197c33386870f9a18cc1a587cb2406170c10e86070c471dbc32f86cd0cba17a41708b2b166e32c451145c38ace199c34387cb24061f343b785c30c0f2b4c9c685e9261a39ea2e1c6cd28ee17a48a0847585ea11d2003c1af041e142c1a486670d0e1f3400881bd0cbe18cc3d185c3035e0d2400881bd0cce142c10786330f46152c1e98007084e0aa494d892508b250ec063934c884f242c2f4842686930d240d7820f105600442e3850b0cce1a1c3ea84350f961de42b389bf26e247b43038ec30a4d181e68f8d07292a34420d7c1af00222d3229ac671263e20cc98540799bda01e224fc49d1e0e05fa167c11d0f861c6213ac4f30bde120439d41af802206bc56b41ed8a2e098416741af869200445ac8abf168a06f451381af10322c4413a81ef0aae0da43318e93192a1e5c590876f03da2cbc08e8dd283db421c59d849f16a506be0de8a27168a155c1818391035e05541a0873703da09d627f84f30a6a2cba0f6cb4503da2cbc2488275209107b65a281ed0a6b2cec25ac7d1059d07b61b488730cc607b413ac5e916ad07b624986710aae37d49b586b32416073c0f682a10f1d06be13a897f250e07ac08a87970a6a06bc57f41a7834e4b2a24fd4950862127a1a4c349002237ac5a68acf156e0ce42f6836912ee11fc5998489959e2adc1b4820f29d613a428282611b3e2c9c3ef820c88ff083c27c94ea872b19ac3348d5686930d2440d8395297a17b45c1439580220d2455f8ad70cc62c4424389290bea076a1a4c61515760d247578b828693004456b8abf0bda0da4331848706922cbc27f839486932afc1b485ed0cc6121c1a48b3b0c2a11fc444888a88ff198c2438275072b1abc2ab8b44869313cc39d406b8b7e01aa156ce290fa61afc156928a824f121c09342ad8bf60dbc81a86268023004415687a716950ab600882ad072a1e9c0aa927503272ce45968ad510d621bc5a8804f89fe156461289531c9a1fcc3bd855d091211fc5f093c70ede1e643038b7f0afe04740c94011855a0554027868306060d241ca9331156e17b40088b4686930ab493a834886b3155c2644349872a121c02784b5069217b41ac44b589fe13cc5914349869212d21acc35915650d26243881b1a560d2492386af0d7e0e7c0c785bf0c5112d66a784b486b32ae4149c559099100462fd866f0b7e1ad4330898d0d6636f41a4834b09161afc1ac862311ce23a41a0829300221cda35acc03199a198c35a46f1855e512c2cf44c98afa29dc91e44b5890e13242df8b69096913262648b69283e414a264c98d096b063c35743ab8bf60eaa24fc7f30aba1e641f2444b984a1fca1cacf03055b013c156831313ee34ac53887a71a1e206c1ca85bf14190e5624385ed131a2832156c04f0f4e206c4fb8a051a1e121c538867d0d1616ec1568559145d0ab62f68b750d5e0aec3318ac4829b165c22541278b7e2632075c99f09fe28ca027c7a701d6049c724859d0f164a6c33e8e1324ea0e941b792ab0702013c1d484b905ae03d41ca82bf1d1e053476d826d893e1fd2027c04f116d049e0758e4924f24e7c94d878b0b3a0ea41d2821f215612e41b783812472036c07a8395057e2e6c747812709923b6c121863320ba12d2093c3a506de0ea425c84e5215614543a6856f0c661bc2075c7a70cfa03ac77c812724ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53bc9ce817a80af02ac0018325008a015c2039243074a074c70844078cfe08c40be4125844a25e44be87590075015e3698057004604942e3853100790496724859d024a0e9202bc3db0462015c71e43f38cae19442c98076864b02ac022800307e649d405285c7176a348c19243f38cfe029492183f304520bb41728407051637ec1914407889a113c34c81d300310fce052821f19ae085401c875b079e0fcc60383e3063a2134a778c9e87e710b44269293193d0f669e682e48743083c6b942d18b3e169c325823111250ab6a0b9325018a0b147cc409185ca0242055c2ad008a0b442c98da10156171c7f185a0815701141688037000639241d0821f074a04942ce8db3074a008c1ec826f0532031c2a880ab1c9e1a621ecc55119a21a62092c023006e53bc092421f843e3f3a1d0c00305a2164c1e785a5075201cc140842d08a50dfe2ab872c85a30114168837e873b171c5da823107422bba1bfc5c70a4e0adc4238db30b950c6e5da803904621bea168c2b7055a055402280030d0619f4168839d004208c41d283d91f9e0e441818e3d29de0d341c783410e6e4914839831b06fd0f6601082310743015c13b439d8f020f6c1ce42d18cfa000c05282d1028e0e9401994b513c102960108231014a38f2168c67d00061e04168839d85ca0e0601c94c913c10b462b38e490b3a0f34168819d833a096c42c81e485a339242cb859d0cfa0eec190838113d10ab602285290aea49e415682d1167611c43b7879714f10ab693c82d1041e20ac7ae848705590116001804506260cda03bc67f0f0201da19bc5c7176a32e40bb83258072085442d932482ef08c41ec8aee81bf037c1fd8407236505b61e6818480e70e941d4838310a50116039800302da01140bb4011994a4e344df865f0b621d64008842485cb165411485a4820b195c875810482ef171c5da8cb910be05fa022c0730006159c0b6826b09d2171c5da8cb91d861bc442f8045194a4e344df820f0cce16c43ac87a2808b18242e38303008a083c0a8894f23d101168f391d51cd20d34022416d80e605b40bb85670b8e088c4de91ed041e2672168c475169905de039852e82db3ad465240738cfa384c0bb83a90ea618240b6825f244e01ca0b6c3a924f219f47098e490ea60ae40bb8a6b0ace16ec3898699096605b49c689bf0cc61d64212416d82da27141128a031db20be44dc41778752182433e8e130ea6159c168825b04be05dc4df42d1a4f219f47098e4907521d4c16882b909d216ec3898b3928ee1d646ae42d1874a0dbc2b384e905921c4c34c84b30ab217dc0b689c504490b26304856704b6097c4df8555031e17cc34d42618aae49bc6e9423f919649b46e942158cfe2782109c9d7253e2f7a07ac48f07be17ec2df8671275a0dd43f687ef0e7e15742d78c9d0dde1354367816480970f4c41240418ab2001e24384c88007001c00186830082012c28d8261107e04f4722849d129a16940de82148097000c34180f5037a012a0fec3df0dd9012e025800303fa1124a5e8ce10bde11fc5f341fd8096000c73e8be709f2001c020820f1c520f8499587cb0aa6524c97540f58096000c10780f483db2c1c19b8acc81eb2f9c27c94bd059e17b43358a628097010400386f7000603d409e80070d06012c02081bd265615a47f140f5800e012c0018683037a084c1f0843b00460f5c916874a8097001c4448a55000e0104001932b0f3a2aec001863307e5010600188fb0006001c020943d09d2247a020c003009618cc485820f01ea010433387a303fa17bc56340f58c66083c3418f5d047e199c4858e290f4607f43e58bf314ce2b32025c003000e18cc333820f0d06012c02084270f45012e3a88547115e110c47740418006001c28280971c69000e0208003000e012c6f9933f10322afc0de851b04c249a45ac8183168a05fc6b08b2f0bda01342488113023e1d6c1a8842b25ee129a025c0410006001c07a9171037a4cfc55f8b3b16b217b40f6804b0bfa3584597835108561f5a0f6c003000e03d48b88b3b008207b459784ed037a358455f8b590bda4cfc5a2848f0ab64c6490583c90e9d07b62a4812f07a6456207ac003000e2064538867d0d1a1a2c26f87a709d216ec51c8d0f141a03d4517855b148d03d62fd923d0fde1fc42ae86bf1ce61edc5824041800e000c02080f50cfe146c0f69095093d0856763817e81eb000c003804122e22cec55f844901ea4cac2fe8b2f0bde0852126cbb705ca15c210ac48f079613b46d440f596761fa45138abf08921eec1f084e90a42154c6b08b2f091e076c2f481af2092308a020c449103229c433e868b09be1e9c2dd8a391a1e17b482187b90fda283491e83250aa60f845254003800e000c1d483a51df20e0471980410ac6223c07a80da8083001c00180411c660ea477c81bd097215c2099c56902f5000e00380030dee04cc003800307520934164932b074208542b48d95073908560998007000608541d4824d05924cac1d08cd7015e0104973817b266e486c3ae80230b4e0adc31583c505a1110659d8b21168a12bc5ab43a193024c920c8d3370eba06441cecc170b490b4655f8a2716a62d5c1688c5b0ece2502126c0070006084c9d38215269a05ea10ac3a10265084ea2e83e082670104099898f08820852099c0070a8e222412683a88007) (q (ReplayFast.packedGroup 6 0x1dc1104091806600f40018073176a530c32d8071002a49a4860859f0cfe16841188381076a0f5c1e487a91df222842a992bd09d208740ba856d266e03640bd870b02260dbc0488b19074235ec6bf8d6b27623c346be4091812212042be87970f361ccc3b786bf09520ac4596821919f6083c31040918742253c6908e591a4e19bc1d540779bd64f8c0f6403d80e6000c8448bb500e220643d48033073a0cdc298849d0072348c01e407380e21b8400a4071806619fc345803324ea00cc18987a700e203ac4fb4071800601c400a803300ee1664019800305ca087c10a801500ee08c401c8ef90cfe02441f180728123126c603860b09cd01de17285a504ee02841f94071802a00cc189800300e227dc51c880f14964f8c5234071802a000c03892790ac21b4c2dd87a7074a0dbc121812480e3153c51440338066000c00a8071176a428c03b809102220b2437883df037a37ac2fe8481047616fc8e540918a9e4a5c1eb40779c9201c600a86e10cfa1a343d3807106de16ec07c8033002a13a4291809101ea0ae41538e9b05b2031c2bd9285053201dc5a480df137e04e42f28483133503d6001801501f219f4048807105ca52d44f080f5069a05e476d40f581f2000c00a80f5029a000c1728104829b19540a2d49b0d31041633e8a6c81eb0b94a7782868123000c00a80f90a461e9c03880330b3a02441538874812324d414293cd29dd01c600a86e101f2000c00a807102aa0c7404882e50d06068c18193251e12241c06a80d90ae20a6420680df09c20d0c98d81d103e61c1c299834080e31e9c33e80f90066000c00a83c90b3a09141e6831f15e649e43d38245209645dc2dd815509d203d40828193090e06b403882b9073201da082c1551a56053c07a819319c604142fd8b1a81eb05541818b2716122d1c57b8b33169603d456741059a56064c6718b1309762c5207cc03313ee20643d38d0f0cfa28bc50680f90d1e13a42ac93dd0fe610d48268a4b0d3e14a207cc033141a20643d38d0f0cfa000c00a8325029a43ac07c859d07a2091445b40f985ca19f44d189f481370b9413b4033802a00cc00181bd0b8e2ed404d8527020a087c1d481450ebe06f42e380f9073a00f207ccd2301f20c6a082d3990a4e06f41ce85c721120964907803c813706f42e38bb5073a153465c81050f9200e42978123013612fa019c003002a1e9c72492790b7613a477c8033272e0ea41d28073008a0ae4165836f032202ae03b80ab0cc205bc68c89bf1af2356c33781fc82df04e42f5816f090600ea0b7cd57183a32ac6b2835d256d04e668a8d031a1628c487240ab9a7a34d467b8d410bd6118203bc077123602ac4df8d5327be341a055c0ab031e155c2fd866f090e189468040ab83ee001c6824077a44627b44028481090e33f2019d2790a521d3409c92430c1200cc12f89bf0bf6063a022c0a7054500ce515874c802b011403b87a7103205bc33f9095000612d400a82e50b4a530c11882ef1f4605ec1ec921a802b011403b87a702de206425a8003002a00cc1148ec70155005633f94c307ae196c32a8d9502f60d343ae875f018a531400a9327063905be03b87a702de01140fc82c9022208842478deb12a630943bd855d0faa1fcc3b7879925060f9483f84a482df011403b87a7022237ac001816f006608a49df90d5055905be02280770f4e37ac1648559022207e440c8003033a05bc2fe932f0f2a480c98f81da85932f9c59d419d8006041402280770f4e20640ce8cb910be211c11883810c96167c2588406833b011403b87a7022216ec0ce42ad827a2cec2ac853503b506760fc81db0d0a17fc29a8f43167501de03b8003008a067433f82ed04520914191419d80ee000c5da85c70cfa1a340018077176a171c1728595004201140ce93cd1e0612ac4fb9243059228ba0cec00300ee2ed417282ed045216540198021277e051c2e3867d0a520f34481819d077508869758b2e83db07b45a241f99bd60ec42798b3a828b167c2c982d0822339f45a94077855a01140018111028a19fca6190950cb619541778f07147e05b46f585c71ac208ec423859f02fe121c11883d709d201dc2fe83b50bd622842a986ae82db14740bf414580060114156811102da4e64293823b0b8e1bc411085cb1d3605143ae81f90c3108ee1678b58844303140a2875d0b950846239893f07de08067ea90e71faa36ac82a41ad871e01c40d6839f073245ea0d6d111072e4462038cb0b16061ed4582403f9cea00fc038416d808a0ab433e816d0006044484a85a5046208420b6c4250cfa000c15681111b2a0f9c34780b58b3a05b2038ce75128206b410082210e1e0df492286c5047602d403843e7855a011451f84e900060444212890307ce1824a2583c90a121d6452884ef1b511096156867d07ae000c0228111212a44842d282118702368410840df81be46ea1c0c78107010f5e1e78af307ae0e02088c1051e06171c0bb8cb90072217c08886d9218242fc0bf440782f612fc1ecc907298a0c72156c04513ee0ab4075c0eb1a1e121c50684c90aae291a192c9f701d6121c1498a2e855b01145068d0f13ee121c40c8313145e2814149404580061ea402240ab879a05ea02bc151105617ec7ae4045864a011400183d9064a02ac0228003055a085402b9275063a171c1ce8c63028e) (ReplayFast.packedGroup 6 0x1674009804909f22152024c025010e022c46c888706ea0382022c003019a0324008803307aa024417380cb017e0c0c71b831f0cfa385462280cd019600c405b80c9017e38dc1ea801d0116486c02280490a4e037c071861500e1011670a81350db500ce002801180220244001803322e20112019c011000600cc3d380448067000c00880cb0116370401940458b9a21e2016c003003a02fc90d86f7096a00b40a3817a8023024400180cd0196032405f8e3700221bdc18e853b1fb6015a008c003003a00bc0088de70f4e08d40558df1008902ae001801d005e379c11a80ab0f4e06f4024887b004a21e4280868729d61f341a4889a81571e9c0018457008b04f443c401180060244012801122e236b499580b3015603b4903804481db1404012879d0d0e1f346b0834a815729bc4af86408023000c04880ab0022007405f80cd006202dc06fc5c724362662008c0cd019215bc065860d006202dc05f8e37004a021c22b893d11f200442e388128157000c04880bf004a0234043801d1c9249e478184e9243600cc49b82d3074a0ae42ce836f08a602aa059c02d003a051c06680cb0c26021c044889f121a054441b88348123024400180bf019a03240658e3728a50246002801480af00c4016801d005e181445040459b4e0fac2f38944806702fc06680cb0c1a0074045802f046a0b5c434886310e2217428785ff090e45d200ac0030e8e02fc00e86e5005a04fc2884003802a11940014015808a000c019927f0e620b9c505867d1176005402b84fd0676089a02bc73124fe0b9c93d8a0b041e199408988bb0d0e1f343b786f306762e1a022c00300661cc41738a0b0cfa06f4001873105ce282c33e801500ae037a01fcb5316ae164422040338006015c04880330226001401f80450cbe083c333879d01661a1c3e6876f11a61f3a059c0f3174e53aa022c03f0006001402b8091008a01de0738076807f000c0028057007e024497d803304560114173813513ea1924059871f14be001409a820f044614bc71487d5086a159c2de845f1cb60efc81b85ef02b222d45c540b384560b9c4fa864914be02ca06fc5c705aa3e345ac8c4f150102ce0028135150902460198003007e08cc115804500ae02cc04880df024204c45f183cf0b8e10fc001803f045600cc02b8045016602440028667041e044c9cc86870f9a1f543b7843508be0e9c41e8b2b0bd222d45c440df841e001408985b90a5a4e7c71487cd0ede23f40ae89c711a62722048c003008a00cc01f822b046602cc002811300ae037c090813117c60f3c2e394e3087e039c5d9939915862aac04885e90d9503ae5978b1115fe2d4c55f94cf16ad037e002811305ce0ecc3249207151502ce173854b252e27d2052ca8909ae095c37e901480ef519c03b40919a92350c6998a89199619bc5bd407d85323624214407796422cbc59d8abf091e41e2038c56700fa4d8c5844057845e1cc2022c0030cfa0b9c4fa822b0e6100fe3988002806749ec0014015800a000e00180150066015c2a4803f0a36060c44b834d01ee030c0e1828719de098c3ee403f802a00cc8b8803f059200fc00a803322e2000c02b81bd047604442e380450b7e428c11083c900e101ce089817e80af005401980570a3620fc0c0849e80af00540199171007e0b2402b822109da01cc2dd820f2146289c56b83c9023a211c10e8cb715fd01ce00a803322e200fc1648057044213b4088867507be01cc03b85fd07964aa48a940778cea088427683e10aa639cc3bf83ed2616076a039c4ed0a8e17f40f683cb219501c6276803c80af00549958032808b171c0bb8bb5077100fe00a8033074a0e0c1c881550ae60c0c01f81a3111e30a41a681a927f202cc0cb870726523dda01fc003002a00cc1d482cb0f524cac8b885c7073a428c5da921b20fa2a1c1eb4033802a000c0198df3103221f401f8bb521121ea410f839d19ae08541f98039252a167c24d83b5008a1524a04404590fa19fc1d281d30d32139c2c284e2807f37cc01f40338006005401990890de2392440c87a9008a015c2968469287a050c8448e490b7214b4925829f033e059c6d1894a80af297c02b860904bd011672488190f52151c34f86990b7214b402b86091dc500ce0018033103200fe3d485c68067000c00a867d09be1e9c0198c290c12194432a803f145e283468783df0bf63b2a01fc3a91df20b14447804505020c8c2d293cd264900ce0198a2f002a137c51c8a0d0cea28ec69587a71a1e19f434684e90b76000c2fd803d07920f2c1728a4b0a8e28fc0be821d007e0dbca5a8dbd0646179416e8cb115a500fe5f68320807b17ec24783df0cea39848a98e6b0ee61db42af848b07d20fb4901877908320594872922f09a900ce00a84df028619f434684e90f4e000c01982e5043e0e941b7838325ce00f401f821d273e074c34c83230b0a0b7412183a920ba0a04038826f00e610140ee83ad05f219bc2fd8dbd09462452039c95513a62744658899680e3050c1ee80ed01bd00fe2d28659064500f63d384df0a8e1a6405292a503a500ce26f81430f4e16ec13583030b3a1b4c01993cd2496087c0cf83a506de090c1d482cb0eea00fc4b0895512ba120c2f5803a8067137c2a3869903a60e9200ac00300e600cc01e90c10b3e2ed400a80710cfe0f5c04885fd24d2))) (q (ReplayFast.packedGroup 6 0xf20bec68b0c961924348908100661aec2d0939f02b61a643788585034e156c4ba4169820e00cc0b4899121021a44262868b130e13a44c2866513160f7c1e591530ab626220b4c169020e00cc330897f098a25c20b4c5ef06da041c0198351085625fc84084c512e61f5c4b841078d0603b40028683020600ce0199081020e04c600190a90261041e0199081000a03b2019c169020e000c01990a915d900ce002803282d3041c019832b0666001456b410781c2000c0838a11098a041c34884e9000605a45704177822e04545e5410781c2131401980050d16199434884e90656283c568815b020e2b22019c0e1000603b434884c50d1613a43328177065e28545828b0b160600cc70683df091e1aa20bbc00315c228440b4cae715be38341ef876d0ef213445714107891e38340a583df0d51040e00190a9134a233c4db40e181c20f0434540e38006042a070c003175e03b206fc10301bd034622593448197000c3b540ad95a6012c44140a987be2a3a036c251070e02a47c18035223605c4036812d126625a2054c251070e00d449980e112d204b4036c387006a09448a2806d1f0602b449990b31422396c87c8daf0da24e8c8b4406d870e00d4054806d0196060c8d440cb84a20e1c1798035228a446c06590210e2a1b241c48933067d032e9b29335226e09ac0e58fc2815b0e1c01a80a981c624cc56d409f813e4c72026d21b00f601340bf4035870e00d412084d904821adc8648251298e0a145538aa906522ab201ad0c9275603b41c38251020e132c105890701960acc7c180a9045a213c0148b57006a034440083bd232e0fd48ce40a9a1920e1c1288107280a45f426580c522d23acc0b4827120420154054920f0159041e9d590c9070e094408394c7050a05a63018abe820f4d4418a40ffa2be47ac2d991ca81e345842d691cc813f17ec2fa8b4e81331714979847b2611009e013853c80eb0ca4564406f94322b2408a897080c713b47394047a40e003e328912100961b6402385a121fa167c10e822f0792018c9b2800f069a18d4103825502d2187c1fc840f0492096437185d11a72329c54a912f1831018e031921b0ebe031407f828680c705a4030841b04e60fe412a406180324aac72740478d2e0184023859d04fe1162023c061282e012c36c8e230ca210e413585a5079e0f3496381e503ea018c037828b03323a3c02387231c4a095412f81d7013101bea0b81f500c6022c21c826b001e027c13e801904a60954103845d01e20a44037825f0e6a131c124825b075e0c5c0eb86b080df17c430e89a10c6252045a140618ca209ac08382890b4a0a14007875f00323a3c0ff825303ca02ec0b1836f00de080c03a8ebb0342175c14d80610ad5041e34b859d020e11620b1c1cd0351041e34b859d08a249041a68cd08097012c0b1859d1c5d02369509294809705f4046854f014e012c4548ba5020e05dc051875b058e16920bec08d109105de4548ba5020e029c2a7880282c7058c046c08d28fd058e691831b1152041c5d2405b8bd6058a029c22f18c61a0402d85a6808b06f482f80530eea01120a6c1eb029905d6339837b269505ce2f781b482df05640ad832f000a2c120b3c1ab0845059669d83cb1a25057e2ac86ad17c1056e565832b12e505660018ae082432cec1968aca802b0054a2583c68043008447540bd824202f420083f91e8902f689284131e8100c66c08234801b29d47668a4e8013008c01a8031006e00240ac815b0c2a057c0fa806302ca00641298e8f070e4abca7792dd010a081c1c8800503fe3ab463a8205253609ac00684c704b64c5c98784670581003613581ff04be18bc12e859d0b8a1ca412381bd017a003433b4165804600d401b92410ff633420afc315049e0acc318415b806e092c011815903ea056c0b2815f1d1d0596011815903ea056c12f8037040e057c00c825306de0e1ca77800503fe31d42eb929b16aa09ac30d861d0c2e00ec2e9415f84be07d420d944104e5056e01a8037056a4114307817303fe4a54185945b032d05661a6921b018e4abc08041578bda41220a7c5491c0d0536281823e828f125428a867b26c20f4466a413f80060e1a005c00b1eaa10441fb8f508273179c768413195da513c56b4039846208a401c4125800630ba090c3b71e950446117810580064eaa07ccbd117962f34044899281eb2b2c1948ae081e72c441ba8afe81db000c36a40e182aa4ea40ad40df838e070c0839046816f2d5c5a98c5b148102ce001802881571cd43164091891e13b410b408989d615642478be10d461fb43f9876f086a055c6e8408784de512c228407182be068202bcab3160a0aec59c40499c820afa022c8ab045e23da019cadb02962c12016ce7504020fec49f401585320adc063834480270f4c2d3401186d60dfa001c003011a0324065801100320e2c00280030192032c008808d00320e2c34b80870112004c00a81c30059004e00180c900221a5c06685710b16000c00880bf003a486c06680c90ae20234044825b0ba22392008c003002200cc00983d510fd004e0098011000602fc019809124fe01148b88e1508be0f541738025019a032c0648e37063e19946f8888510f21e743d14013806600440018091008a45c470a8c4507aa49fc0128087011602243f18135051e14842a288290982) (q (ReplayFast.packedGroup 6 0x3c292851b007e192c2d0859f00a20f6c02e8029037a04140298076807f003c022852100b216842cf805107b600fc02ec0050f524a6a01fc0590b3e003c022852100a20f6c49685a10a4a00fc0828053037a02c4030869d02f501660228651001e196429080590e92146c157803f1225016603d85a700b2017203dc045001e164c2908ee100bb00fc0bd4045808a00b401185890a8a00fc007805d0b4e3b840c2405d808a00fc846405197021682022c00f005a16242a28549007e01142cf86910cda014402ac00501650146007802d0b12151401f8549008a167c336800507b60ed40018185070e528c0cc806c808b00b42c4800f0a8a318c01f85930b3602ac234403f805a003c01f804500aa16842d386510cb2192c02885dd0e9101568588045808a4cdc0c494b0808b171401f802d0b1a05e418080450ebe064a022c02d007e16340bc83010a36003c9958c831c66171409e8b53069a16941578105069e0ea407b864726ea02940cf8b2104220f2c7df80a9236500fe3a989dc805b01ec02a800f03c601743d280c3005a0114082402d80f600b404c800f032200fa02ac02d191201ec04c8553001e43a418c80b703222d4c02a808b0b0a0f7c8e691d30356100c3ae91b6811700b418c805d0f4215c406c800f24760e2c04b407b8b8a00b4045807b046e4bca02ec02d015e01742e2824d0c6902de18c863080bb01742a9800f016d02be05783a50c6202fe0018bda815f00b404590e9098e0e9204bc0190d3101ee874838c80bb02cc002800f027a1a0c01690e9037a02bc99b81b5026618c411b8318805b022c2b1802d091a2fe4318402d801e022c05f86ab0aa600b40c880b6805b52c401693370eba065403d402d801e022c05f80970d5606f4016813d019100b62b1800f011602fc3188ebf0d563a340de80d30aca167461f80cd0f164a6c7d1819b24720d0c016805d081a02cc1cd8a7c819b166491d928f034e00a4064c45f01d502fe2b185650b6a52c435585630aca16d40de800f01b62efc7cc408b801e0324355808b017e385408240bf801e0324355808b188a2374318408b837a02fc0458677003a00bc0028235041a21e2064c0cd019215c204cc099019203342b880990be218c4355801d005e003c083813d0166001472b4107928617fc4a340998be2154c0078c4103224bcc04c85650ac616d405b40998be218b46448c410322071c04c92f316a6003c2a9866f00aa1a642c2810516a60f7c2c781cb0a8a0a0c03184ed22a61dec0b2876f055502662f892f3188212340028c4103222d4c04c81c718520b340078106839706247874107820e32d20e3c5f1001e48ec00c81e325e637341e18b53037a32d400287a10ac6041c04c4191801e48ec09e819105b606240304191801e04f434181c7045e06420e3c1330165069e23c85708267003c09e80051852062400190a9265604ca083d36d0cc617fc6ba8d630d722a8a04cc5ff15a501560d38d62801f0f8404c81bd07c2151c02a86990ca2003c2d2823d020d01561f085470d325174007936500aa18d20dac3c500c106b60078698816f4db405b41ab83b2474a0d3c5910cde34245d185e70bfe38c20d0c5930b490676002800304a106660cc841507fe46820ccc3fd1f0d064e1d4810483230b3408241818cde06ba0becb5307be2cea02ac59d08b2015421d41738b8a04120b4c68b0209041e22a91851ced040e0018aec81df0554070c0ed000a04c201ec03d000600cc572403d807a001409880938d16192c324803327ca42fc348403d8006024c01e8d230a9e042c3be87f6807b03bc0498003007a198433180e1187607145e340e181c203bc01e81f102d103be0018adc807b038407781f1007a000c081403d8126071401e40ef812603b407080ef020e0cd401e80030e4e07145e6403d807a03b2083c0ed0066000c61e872727c903be04980e109ee15642bf87970ede000c3eb80ef1876071408140ef89ee15642bf87970ede1f5c3388a7b00060cd41c98df50bce2b4c0e28ade8127000c08580e1020e07c407680930e4e03bc00186bb15ba473c5548ae104ea05a62408e4a820f03b4049872701de03840018c3914a630f40f5870109ee156433884810f2e1e6429c855d01fa2f1c35d8b730bde17646fc8639285e394207ec00326f1024e07780e10006024c61c8c3b14a6198408b81eb01fa1aec081d379178d03f6529870902e62dca049c0ef01c2000c07186bb15be284456e91cf1552198408b85ef01260d44210925a81df03b401e80fd01d90386081800301c203bc4d380fd8e7243f2077c00301c21a442748033135e1c9c4d58559265e1e5490189b300064c7c4d840e58ce2156424784eb0cc237d441c873b06a21acc9b581cf01de10c423182a101fa134a070c103007b4f94019c0030066041c01e89b721021a44262868b135613a44d4864b0cca26c41ef879322a6156c4d6403d80660384083816912c61a2c32580e50b3e0f240be895d2102256426289570d2213a401e907712c1039601980e102d2041c4b1868b12ba42044ac83df0cca13144ab869109d225541e580e522a505a6019816903024204262819113b2274c4e88661091e064c4c1836d13b6365c182886c832705f40c041918302151c94b868a82d305a40c0c033020703b4002810282d305f40b4403d8b7e) (ReplayFast.packedGroup 6 0x34e346864d022649e437486c3286a033448e86650d222334572866301a631ac5308c55137e31cc1b58493241a31fa069c5bb0022021c62540118bf6198c2f58485131a004492a40cd923a1a34327811305fa1a442dd86650c9a233493c8bd317aa17ec06686c30dd22b3c5e4938d139d033608980cb0199034608c811324f2021c0bf89b4819b1a3432782fd0d22233493c8a3d17a650f42e28bd50bf605fc07c40cb8d1a193c08982fd24f205dc065817f12cd032e93c868d0c9e044c17e8177023a05fc4d440c9961a288c0f78b488163000c5724093955e0aec580408789e6010203ec6150d7a057a017c4f7105d0076017801d0469016e0d28bdc80770ddc363402d805a00ec4b3835d12d500ee016800512da0d6c4b5402d81c2016c4b7802d0a8e00ec4b98979010e0f7c01685471a2e39b202dc02d001e014c01d897300b602444b8405b805a003c02985eb0ce2147c241805b075625e202dc02d0a8a09e201dc02d001e014c02d851302a625bc24185eb00fa25fc84085bb12f200ec4b5837b043625a203ec68301c1016e07089710cc200b4007805300b600b44bc800f00a601f4241896f0a8e161c2a9866f132901f6016908112f216ec007898d00a5016e2f2897a805b00b44bb805b090e25e403e85bb09d225ec7f987bf086a024c2be405b80b64f94070402d80b60384016805280fb016c4b880e112ee01f40298dcb0b8a25cc347848f09d6192c97f859f0ede270203ec07d12e625e402d897112ee13ac020407d919a038202dc0e112ee02c403e89730a2a390c6e5896f044a014c2f58ed7028e252c02d896d000a259c1b5812712f101f64bb80b101c215644bc804100fa25ea05ec00512cd02c6070897709e625cc721896f09d2372c02985eb044a25e433783ab0127155c4ba407d80a625dc2e280270d1e192c98f859f0fda1fcc1e4876f086a01f44de896f09e64cba03ec97712e2123c81f402780a6000c03b802700fa171403b8027016213a497f876f017a024c08440bd8ce2156435387f3184a2b7c1948b0281632b04562807d01a22b2203ec52301c5009e03b85c50986009c29182c3211201f40e281e90179009e2ac80770b8a130c27492ff0ede009c049ce61079248fa013c5c509d22b7c4288b0306f21c9450c86c7004e18b431a824d1b122edca228189028101de2e284e9000a1564338807715a20f7c03d85230d162b24325879322a501de03b807b8b8a024a03bc6630ce215642e285230d161ea432592ff0b3e1dbc1e4924d16522ac41b481af1655014e0578a2500ba014c5a5807703d625f40588b3924ea01ea058c0af144a03341d28b4306de1cac0c68afc80ef033402e8ad5015e28941b580531696198c00180b115d62d64195897d24ea2ce403b8e130c921c4c06d8a1280ef49d459c8053169601dc0898aa1165902be02e8ad500062bac064805d15aa01dc0898053169604bc59680cb16b202bc1d2927506de29a459c407780062bac03b810701a62d642a680ea824b034c5ac410780ba01ec512807700062bac189805d15aa0b7c1b580770cc62ce4195897d0a46384c3268b5116861ba424980db1c122d52075c07700ba2b54195939512f901de02e807700f5036e3758b5481a7017406540cd80ba02bc56a40c9865625f203bcb2d00ee2ce4247805300ba2b543318b4b0ce230943f98be116aa3b9c57e835105c217241a34077a4ea01864be800300c22baa02ec00315d6001458780c915fa014c5a58077144a0014587800315d60dc4171805d022604d4596866101a62c7c14e80cc81a713fc49183cb1cc5017602e8b5906020bf43278e13165a19840018aeb05c60014587837105e617e4066cabd1b762d5203bc005161e000c575805d16b201dc09d82fd065e196c8bb897c80ef014c5a58005161e000c5758b2d0cc213fc03b897d10ca04b4a3e82eb15fa0d6c1b880cd163e0e3c1e580d3073e08bc5878abd05aa2ff48bd808f1db5034e0298b1f169632541178abc819b01dc8c1897c81174ebc76e4077800a01da02ec08b000a2c3a029c05d00062c3c575805306622d62064c32f12f9014e0298afc8183045c0a640b787961f62059c5bf19bd02c600192c4815f000c91840a988ae3b0a052c00328e502660ef810c80631b6434b94e700620a0460d81df035a323204bc5e7088d014e5a18097144a06340018aeb1be6014c59c4097812e25f402e8077961e0cbc03b40978a9203045ac805d161e022e00191f480bb01744be808b24ea2ce45a8932b165a123c0608547163e2d0c2ad8b55263a1222045c00500f7032c5ac405d80ba01de0018aea80bb0cac02e4061865e0cac587805d800a2b5202cc00315ca5004567405386f61caa01fc5ed1d3d00ce2fa815e805b17149f2400f807e02cc001800f000a2b4c95f803e801f014c019800f007e16ec016805d00b204943d4863280b3000c3868667240900b6016805880bb015401f405386ee00ca01fc05300661714016800f16a606f40308aa315062a2454b803f079604e43d6877100b9018601985c5001e014c5a9806116ae2cbc1e585e70bfe16442048b450272202c03b81670f6101de20f864519da04e2030c0330b8a003c590405d9da60166274858c80a700cc2e2802d0a8a162429080e0808b0f2c732403f95462a5c20f8a82806700cc00180450a42)))) (q (q (ReplayFast.packedGroup 6 0x1160038966807b00f443b800b0a4a147c00280450a92037c04280831852388c0ff825300c34a8c0464045807a21dc00580050a4a13a4030804512ce208408b87c511310116035800b0a3214942749207008a018a035c6d91c45011602287f9259e2042022c08100fe04643e2804510621ddc21b87ae80c7020403f882d101223cc26e87ae80c300f443b800b0a4a147c0028007101900f601e8877000a018400387fc80c301840058523120a49d4066891080c3002c291927500c21e3423e80630f3e01aa031c0610f0e157444a8063112101ae03087870aba231446380638aaa018c4304061810202143c891fd120100f604080851276249c01e8917092600142a08acf0f1a11f43cf8af6807b002c27480050a2a49d45678b27102a04643e24015a4ea00b2008c0031045001e01e800706560554038806100222b2c568806b15a5004601e815500e201842438015000e0cac077867b0d1616ec5688073158e17ac0084073815a004200ac0070656283c01e815515a601c403080150f361afc0598ad080e303bc039800b007a15cc0aa85c500ee4f94393816e807b001c1958ad1000e0cac0778acf1be62b2c039800b0a3e2b2424784e90cf2052c0aa83df09aa1dec3b78e0d141e15249048070800f001c0018ae6800f055404480b7000e03046f980cb007a16ec0018ae115be38343b983ed184e2ba2060c51f001603f2003c08902aa03f404480b70006001c060831315ca2b8404380268183032c0018ae515be030457140cb82aa000c065807314220ea42a4875300e301c434c40cb816e055401e8003142217140aa80730cde000c572803d0b7601842fd83a506de38ac352920f0fe21cbc56e40b782aa04c2044c003158101ce0018155021501be18980e0809b0c4c93480e0806f2c4451381ef1699006e33a867915cd00562868582802319cc2fd92550aae2b32005c6910b8a001400392791582233400580071595002e0298011000e002c4b38087159e16349958553247a1fbc2ae80631591002e00888cd02aa056c0aa814b07be13ec00a90c6800f1a442e28053000e013401b4007a4f22334346800b0022006c026944b000e192452f943d05e6050c57083df20f613ec0164007809a004493c8007010e2b92003c8cd002249e44d58c670a1a001c2ab8c64809b060c037801b80e649e4346800b003600441ef85fb0c2a198c34885bb0cca192c32685a5043a022402680b7019617942f0932118bd032e6de834b113902de008808724f20d7426d943d15ed02262fd87730eda1ddc1f686bf240610f475090e50c860dbc17b83a30d26385a039c01b119a49e4570404d89da4be200dc01b1f7605fc01bc32b0059006e00888cd24f200dc2fd801a806f23346c481608037006c01b91d323860fd47d94037806e46dc1ff8f96806f0fc42058fa0803700dc00d830f2186435c20190d0806f0adc14c8037067900460088b470d2217145a888cd166a121c34885c509e6027c0af40118d1a00443248a5e8023004434885c516a1004600885eb16362a1c3464011a87a004400588cd16522cd4017836b144100be276883880230014568400b8d1a193c08982fd00160044017804d180a2474039943d02fe2b3c4b386bd011101ce005868d0c9e044c17e802f02fe0eb2026c0d1005e002c346864f02260bf432483ad241e00bc005804d19f204644ec404d805e002c346864f02260bf41d6943d0022032c19589e7016e2802017c6910b8a002c089868d0c9a1b0c374864f05fa00bc5678c1517ee4e1c610402f82261a34326800b0d8623340c786e9286a0044065804d005e04544fd8a091402276431d8a06805f2a6453f8a91153a25742428493005d0136346864d02261ba436194350016013454c8a7f15222a7431d8a9a809b0dac331868d0c9a044c374800b1a3a002c089868d0c9a1b0c466818f097a19949b5836f07461d7c0c2401180161a34327811305fa193446683911822198c0088d2d286a1b0c37484bd151a355c682818f0792046c1b58115123a357c24285eb01a61602008c68d0c9e044c17e88cd0016304408c80d113e5002e46681130d1a1934348864f05fa01340088b23097a512c2ce806f00162b2a037c75f0751002e17a800a80230134346864f02260bf400881a300e605fc03740738022044c03940d39c4e38840f3870480e71a3432686e90d86193c17e86650d22171402985fb010e2b3c58c8b3d0cc60dac2f584cc802301cc026868d0c9e044c17e86910b76199432688cd14321b0c3748a1f141e285c008891d00a501ce02680cb0d1a193c08982fd0c9a50d40688ac9065625c2026c073009a50f4346864f02260bf4507811702fe00b2026c07302260464466802d030a3f140264073919a01cc069868d0c9e044c17e8aca80e701cc069c119005a03460c183a901ee0132066cc250fe60e52039c48f01961a34327811305fa2b3c275855900e6259c92c855d0f324b8a065d27901a20334065811d023201cc4a840cb81a2034c93c80cb14ad034606d80d3123a233493c943d01a2315c6308087164d0346a1e8113123a05fc06d80cd119a49e408c89ab01a226ba06dc0d3019a044c93c8c5d023205fc4d840d3819a198c48e81130d1a19344669279286a1b0c37484bd0792034c6348a5d18a231f463b8c6f06d617ac2428d67121d) (q (ReplayFast.packedGroup 6 0x1745718b070bda19cc1bc832f005a020c59286611b7a17d45a040bd8156008c5a240ab800a000ca1540a5814a2c1c1b38a1c814b001450e836b1599009e00180051622009c2e3407b861a4fea03bc0370d76035a028c0370d7500a606880fe804f009c1c88104804f003c576802706ee2d145138b4d06aa2bfa013c6bb0722008c00180291622009c3308023037a000c01480e716a62d5c5769323157d009e00180291cba008c0528b2f0046000c0148b530cde06f40738cb9015202ac9b68387294603346de8eb71cde16b47554023804e171400780cb00161e9c274807b26062e7434580050046192432580510a7a167c10e83c907b6483c05e80c109ea3f1c03b40d3800e00b2065c0cb004e1c7497940cb8b8a18d2011c023253632e46918c62804f00dc39c80370b4208bc3d4800f0c2a000c02c81690d22009c33d80c1160a0ca406540d181e216ac2d491548183003c30a80c1159d00de2e287a9022200dc16980d101a5035e3d4810481a71ea40b94037800604f42e287a9001e0414a6c803b29460e1c01b9118816f1b0405b82e901b9034669889ca819b07ec3b240cb801e1854570802715c903060138aca817b003c5938615004e2c8a05bc3d1034101de50f8077143502ce9cf86d30b4902b6a62810080230044072409980221b7202fc01100bd0236265935c8113030c0868864810b49d405e40839c2604d453240818a46002a027c011009d01fe0018ae280e7147c005407180060cb4571406b93c60cac62c4067989a0cac4ea406394e62b5a030c003103d01260908158802f15240e187eb111d0046001884100220cc400b403d8bca0d2a00bc84b000600140088841065a20ea008c011002e01245938927007a23a443b808115ee0dd43958313122d012601e84a10111005e00780170f6210cc02487ab0f721ecc23e8011007a019c031833910c1005e0428083002e0184024c081010a24bc3c888c30a7e2424490855317d1005e3c6847d007a0204041807111da22cc4684011802e00f4035882710620124008406b807a0204042806b06ce238c3e38789083a23b4038c08501060182035c0710102021403581b10df21e0c3e388990652000c458406b807a0204042807f111a238c33187c70f1a10cc21b83510f5e237c476801700d600f42f3871311b501c601e8081010a01fc03888e30f8e1e3421b81b3022649ec4538355117901c6040808503621be43c187c710ad019e040808311aa22cc478406380c6005c035803d11b6481c4744063810a020c2ef87b308fa005c035808111662bdc90388c080c3178c430401790ee00f4031801680930de404080850f8e219c6f740178006012400b8081010a01fc3f3838700c201c4451837900cd01c600b804900c20e1c3f38081010a01fc1ba8067a1ee407c0dd869880c302040428881117a23a4453835f27761d0c21987c711c5012600b80810092154c0018061110222f4453835f27764fd464d4061800601242a98081010a020c42288b306ae1d0c31e86730866150c4584049810601840338049117a000c1c388a306f245aa024c0670106018404080490ce20d5c001808301190126041806700c2012403f901b036e41c40dd807111c2508c46f8073011b0e1c453837b22d501ce93d816d111a0464403407180ce020c0308375027e45aa033c86100e201240398067036e01840418003070e4434837816b002901ce030807f010601c409f901080e301cc001807080e70de4a1f4071914e0dd4451406780e2019c04080830ab219bc4638c7911c101c6030813f0d42020c88691670af217fc49c406180c2012600b804904ca099c06c92908093020404190f300e2020c04090f5009224e42ff886080930204041804921e101c6040808321e617c4040808321be019c2bc90f080cf020404188e915ee31e43378860809315e486f401780e2019c024875500fe02140419017002e407ca628756802f0214024807f00ce01cc81880170d4240ba039c0670092005c042807f205e01cc1899005205a15e4044407380ce01fc04280490eaa372480f8fdd002e40bc03984cf1b12409a038c067009201fc0428083202e03643aa80d70315012600b806700e202344f2807f010637546e49011241e020c03f89e51fb2406c6ea842f00923af42678072811b019c4f2807f010637540469403070e026470d867d0579023603f80670106407400b901b0d424042038c72325421ef4030801700ce020403f8ff51fee1a847f4401780ce020403f922b00e2030c06b81e10eaa2e940df842f1fda159c00b86951dda0fec7f8407180ce182c2b6807f010a020c80b847b08ee01c4430407391c20dd446340718ece505c806406780e2388c3a680a7011201cc3b6806711ea238c464890506b619843ed85e7125d019e04080850f8e155c3c6843308fa1fcc04688bd11be1e7c64d8491111a019c453408d810202143e3878d08fa020c45988c127c62312044c081010a020c474892715ee2c9c31b88b280e70204041873d00e6238c45988c880e71e0c04080850f8d0126217867b1d4a139c02480d7021d01c60dd80710d31018e0318c2900e3021403f80831c4601c46ea80611bbd01c671194e7014e01c4a778269003203646ee40719c4602140418e0b1d12180473c8e9080c702140418c291c464f047448e791c65) (ReplayFast.packedGroup 6 0x382012c0d524d5005e0158097002e00941b580b6804b000c331802506961fb4015803b074a01ac1b78673146a019200bc03d0056005c3318025015a02841ae800300d605d4019403d805600ec30a800313d500ee01d8d610056014c3d48025010e023c1b480a106e611f4001806b01f6019201dc005005700ac0928071007602dc03380650cc217d401d80e3007a1fb485a804d004a0dcc23e83751b7a18fc46b818d006500ee00180d1005600ec17980e50cc6009402880bb015e19cc6de85f500c9014601d832900d500ee050807100d6021c1c380d10056009401d88a501d900ee1ad803b01ba0b5474b871b030e033c076402b80e201dc047836500ce198407b8379004a0dcc23e80a105c600ac032403180f64f1a012c02500c20144179803080a30184043805100490186030805280bb398405c805c80c31794032405d87be16fc20b404d8006029a01bc00305e1009e02984830131009604785e900c900860108fcb00dd008618980e1006e00841899087024601841e483d1009a009c01c80250196030403280330906018a013c313004200dc934908700c201342ce92fb00ba4cdc06280c70c2203c406d80fd004d017601b802100c216741899269210e013497d851701e203f40738eff20721044819404d862601743d4908700990176189807e806f0c4c039806f0a2e367c2d08037014a0136007802100c20f24026813500b901ce03980a5855201ba039c31300e603b403fc135020901ce18980e10a2e060c18980e1004201343b185170626163c06f8061079200143af828b01fd017607580fe804f039c81e4021862612cc6cf8021096e171c2cf4021896e16942a6859f006e12cc013822b00421b9c0824027804e346a01dc54f00e602642f785eb020a017401d808e80e701cc2a685490066040c08080a51ac2088403f8dea814b01cc2a785fc80e7153c04c80330a9215340808103014a01cc1ba810680e72c0c05e866102ea01cc05740a582060404019854d0a9e02ac052866101f201cc068410781f2198403340f9a6d618f407c41038a9200cc2ab80ac820302841ad807081f348340324097800a021a03fd485070901ce93f80e080c7025c80480f8800301cc000800500fe022c03180b68117149400540018a92162c089800f0a9207043b4808b002e15241a68699278239e400081ff04a6175c032407380e64cac07040ff8132023c04388ad016d0206040807e81fb16fc02940f98bca4f3a03bc02300ed00d6001803481af008c0de401195be004457240318046035a013c031004d018e018806281ef00c408140f3806205f2078c03116a503be01880f281d700c4a6c40e780621b5a072c03104250036018800c81c700c423640df8062253a06ec0311f19036e018815081a300c4a5140cd80622faa065c03111fd03060188948817f00c419f40bd806233a205dc03119e902de0188a26815f00c462440ad80622d32055c0311921029e0188c36814b00c464c40a180622bfa04cc031164102460188b3a811f00c455f408780622b5a038c031162101ae0188aec80cf00c4597406580622d5a024c0c7015900c6001804880330ea400c80310caa0bec0694019859a0b1401880330346055403380a704fa01ac03881a902c607fc00c819704b6174429b8ddd24c609cc22d82550176097c032857905360262038c031069a019a035c2c500064f0c1d240678d2e09dca7381c280631a5c32a807f10ca0ea414080310385006691d80bf0031005e03f88bf0a921a64025801701420d34001800907b64864668851b102d018628b874480ab00b4572832f161101262e080550fca015434181050092018411c805280c301543f280490d06199c2e086870fa60fb43e6865f01ae06f403085ff0b6e4a741858aa920ce2842024c68300aa041427c87c100921bdc069404f805a0944034403380d62c1c038808f0066021c0028067009e034c59280af24ea2cc459f83df0b7e210a019c005000e019c005804f272e1454019408f811e02440434033810e023c21c8067001613a401940918902120c6b4408f80ce013c045cfe500fd021e002804f000601c458b80d3074a022c40e89eb036e2e9203fc00501a501c601180668067019c01189f913de27fc4ea8485006627f2035c06b009e01fc19781c5005a2c94a3e8661045e01c2035c06b159901c655a8af51c062d02035c32900fd019e5a2806700e200145664067800650ac5a2404f80fe019c1948b07000601ac0278b4480d701c4033c08f1599013e033800b009e1494055802313fd019e033800b009e149428f8519284a021a033c00b009e149428f8519010e01ac02780a50122123c00584e90a4a147c28c808700ce011c055895b02ae2622043c08f014a29144b38c01181a13c404885ed17ea011c5b2404f811e02dc93a8b3d009e30340118c19010e3052027cb3d016e49d40aa80bd0182008c6a98931009e35ba060c0b7167a49d45988087167d02f693a80811a52008c69c80871a6d02de01680ab800e023e05e822f1c2a02dc05e80ab011e03040288d768183023c011805c811f02f41178e151b36000c00280c10196023c59240cb8bd62c5a060c5bf167d023e33080a506961fb405e808f1a1a31347538cbe811f198424183cb1c3a388415c808f20bd02f60028003017a02ac0528b45156a))) (q (ReplayFast.packedGroup 6 0x6600680010056002c002852500b1005e0008d8919120a648f291e1052a3f42005c0010016000c56d803522b60c3c866400b801a0004002800b004237cc58184ff00b1002e0008005160a13cc2768b03185a0162004c01d0ab2391a003c07515bd000600280d3001a001c004800b09d2005c93a808b00022ccc50d8b23023a00fc029848704c200ca000c00d002e002c274800100322ca4020801e8033003400080070012002c274801b16fe452c011801914420a4c029401b801a1db424780010036002c274801c803f008c029401d8ef2480c2ac80308003003400d8679002e022c00584e9168e000459383df091e12943b692030ef21354011830d21ca014a00dc00d011602c4006801d000e002400584e9002e000c56f8ae71422006c2ac83df21c6452a00ec00d24ea0562000c001000e002400b8f1e80330004004801700a6121c78f400f9b72014a003c0190752003c16d802d031200fc0158053004a007c0bd800d00161a2412a9275000a005c08f8007003a4a6c136400784aa000ca028005000e068c135827b0d3206e40138ceb1fe2403c7ef86d12031007e006800f00320ea416d802d007e014c012802b003e49d40019405002e00bc1e486df03921824014402fa47e0032016c00d000a005c045814e80330014069802f005a00640a2800d001e00b400c8005002e002c00f803907b6318c34480368073026c016402f801a0ea401682cb074a002c34a8e5f243500b6001803f13d5007e00f83a502563b6a007c3a507520a9c025803f001d002600680050072022c5678009158e12040168017159200bc565800b09d2008c029805d15a100b60048005002e32ba015c00501a5003e85582d7013a0a8a004c003001e00e41d480a3074a153c9078009254a00b2007c00d005e002c27480050076003c0238acf006600f40158b34807b0034243800b09d2001403e400f801a00f401d802f001613a40028023008e304c5268c21159e19d42ac8033001e1dec2ae876f0f0a1e6402d8b7e807b003401d802f001613a4002801717fe3014011804718120104567403b800a005c564800d00460034330802f001613a4002805315a22b2c55386330bda123c61a86cb00022b3a01cc005008900be0068005000e0212016c69916ee2f6c024803328761742013cf711eca3c943688f34804b121c9ec40178102003200ac007000b000c0068017002a00e4002815500aa0e1c0ce8027001a008c0298487223205c47c04017807a00ec016804d004e005c0ce803902f63cf4096808d211e035406c828d004a0a941598149223a443c88f81d521c203a4237846b00be445c02186ff2229005e030800d0072020c002819d004e05ec089812d00a2005c5998b270ce62bdc1b08661091e129401782e30eda1cf419383530b9e0322026c00d007600b4041819d0072013c8508e0f009a018c013817b0226005c339830700ad018e01d80610059013e026800d007600b4041819d00720bcc027830f06220c24737805700c313a4013818280af003401c803b005a020c002819d004e05ec089812d00a22ccc57b8b2706c2123c252876d24061cf4193916306a61754064405180a229a445c8b0480a32c0c0f78a18809f2b8457280bf15be1cdc03c8a68809b00e40ce804d001a00ec0168083033a00e414b8ae115ca13ac56f404d809e0134572404f833a0a5a026ca9315c100ee0ce803a8093077c094403d800a0e1a01cc19d001a001400180391be600f429294391866193c0138387004616740248d8905fa027c0368f8908164662024c049009a3dfc205919c809b0fc41fa8f828093465c7be83ff232500f60018387005a00ee0138068807300e4002802700060e1c0274039826e0032013ccc1069a009ca3e812d266e02240df4027804e4cdc3904027801a49d406380c30ae2003401c8083000600142c6803b004e2c9c03684ed1665009e0018005070e009a01dc17f007300341a680050092030c06280390d1205e4292857b00760bf4006852502f2000c041834d000a0e1c32d8761012a06746d2803d14923ffc50d8a19143e133c8e2403d8006284201dc0c7053100e6495800c8057121c1ac4017800a000c56d8ae115ca28dc56f4013801a1a4400680130d1a192c059802a80270034011800d002e002c17f8039002612dc05a40398cae126424b84ad0072169200bc00d0b761514010800b0ace00ec584800d0016008458280330a9615542798023001a002c00b91e08077003401080330a8a159c041854d00163c0c2a5803d007e0b5401d84810aae47848c484f300ad00fe011800c807b00342a280830016016201dc00d00161124663800d00160b540498487007e461c2798b94802f12042438cc48027296425e86f5002e004a015c15d0059005e360800d0d1a19f401085670016005c99b91f100b20034005802784a215da009c0130c96169200bc161056e060c10440138d1a0036009800d0209004e00981c5002d004e00680a101de00cc00b802101223ef405b400d801a1ea400b80210b8e1bc401d400f87be2462006c02b0026003c07880170042035c006803300ca0334043808f0cc60602009c0170042171c01e8013004e0abca2585a2807b005c010802b25360adc2e3803b8076009e07880fd0b8e005c01080f3004e472a01dc01701520382015c0171fce) (q (ReplayFast.packedGroup 3 0x2e292800c801300045804007800200340158009000a002c00385230026003c2c78058801f003400280090016001c010800f0056148c27985f7073244a2007c00301e9002e006802b24ea000400680090016001419483790056000c56584ed0bee01642928ad1002e0062005c00500062b04006800f09da130c00580090056000c00a80110a4a005c573801987be471a008c3630942000c00885e515d1003e005800906c600ac00686150cc2000c57093030b76003c574400b803e0032003c003000d0026000800d0056002c2918b030a3a2c1424784e9007e006400d800100060024623401b8002000c00482931885) (ReplayFast.packedGroup 1 0x7e0004001800b0055000e001803f000a014c000800709061eec0048ac706522b72000c005000e014c243800100b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40251 : (runProg 6 (evenMask 217) (s40251,get4 s40251 0) p40251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h93 h94 h100 h104 h109 h114 h115 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R Z6938 u80 80),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4884 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1828 36),(R Z5374 u109 109),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2837,Z6168,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,Z7167,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5008 u117 117),Z1114,Z1114⟩,⟨(R u36 Z2041 36),(R Z5511 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3069 u115 115) u127 127),Z6452,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4555,Z7396,(R u1 Z398 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5116 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2254,(R Z5717 u109 109),Z2254,Z2254⟩,⟨Z3458,Z6730,Z3458,Z3458⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4770 u93 93),Z7705,(R (R Z596 u75 75) u92 92)⟩,⟨Z1584,(R Z5228 u93 93),Z1584,Z1584⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5863 u115 115) u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3722,(R Z6851 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4059,Z7005,(R u65 Z22 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R (R Z4916 u20 20) u84 84) u115 115),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1885,(R Z5409 u115 115),Z1885,Z1885⟩,⟨(R Z2899 u64 64),Z6240,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z290,(R Z4313 u93 93),(R Z7218 u75 75),Z290⟩,⟨(R u7 Z1149 7),(R Z5051 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R (R Z5559 u93 93) u109 109),Z2136,Z2136⟩,⟨(R u63 Z3231 63),(R Z6516 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z469,(R Z4607 u117 117),(R Z7461 u80 80),Z469⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5146 u20 20) u84 84),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2281,(R Z5745 u115 115),Z2281,Z2281⟩,⟨Z3519,(R Z6757 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4794 u115 115),Z7780,(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5268,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z5942,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3784,Z6868,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4131 u20 20) u84 84),(R Z7044 u75 75),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4939,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1930,Z5436,Z1930,Z1930⟩,⟨(R u57 Z2945 57),(R Z6308 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4379 u93 93),(R Z7268 u75 75),(R u71 Z319 71)⟩,⟨Z1206,(R (R Z5073 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2188 u122 122),(R Z5603 u115 115),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3341,Z6620,Z3341,Z3341⟩⟩,⟨⟨Z488,(R Z4700 u115 115),Z7561,Z488⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5771,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,(R Z6786 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4823 u93 93),Z7813,(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5307 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2674 36),Z6016,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3833,Z6888,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4171 u20 20) u84 84) u115 115),(R Z7073 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4963,Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z5470,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6376,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4435,(R Z7298 u80 80),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5093 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u75 75),(R (R Z5627 u109 109) u115 115),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3390,Z6689,Z3390,Z3390⟩⟩,⟨⟨Z553,Z4748,(R Z7626 u104 104),Z553⟩,⟨(R u62 Z1510 62),Z5198,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2423,(R Z5809 u115 115),Z2423,Z2423⟩,⟨Z3670,Z6811,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),Z4859,(R Z7843 u104 104),(R u71 Z746 71)⟩,⟨Z1791,Z5341,Z1791,Z1791⟩,⟨(R Z2744 u61 61),(R Z6084 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3876,(R Z6915 u75 75),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4007,(R Z6942 u80 80),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4895 u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1832 36),Z5379,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z6184 u75 75),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4258 u93 93),(R Z7175 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5019,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2048 36),(R Z5518 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3105,Z6472,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R Z7415 u80 80),(R u65 Z421 65)⟩,⟨(R u28 Z1344 28),(R (R Z5120 u20 20) u84 84),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2258,Z5723,Z2258,Z2258⟩,⟨Z3472,Z6740,Z3472,Z3472⟩⟩,⟨⟨Z605,(R Z4776 u109 109),(R Z7724 u104 104),Z605⟩,⟨(R (R Z1602 u93 93) u127 127),Z5237,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5878,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3738,Z6855,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4072,(R Z7017 u104 104),(R u65 Z26 65)⟩,⟨(R u114 Z897 114),Z4921,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1895,(R Z5420 u93 93),Z1895,Z1895⟩,⟨(R Z2904 u64 64),Z6260,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z294,Z4320,(R Z7223 u75 75),Z294⟩,⟨(R u71 Z1165 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),(R (R Z5564 u93 93) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6572,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R Z4624 u109 109),(R (R Z7479 u80 80) u104 104),Z476⟩,⟨(R u28 Z1395 28),(R (R (R Z5152 u20 20) u84 84) u115 115),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2290 u100 100),(R Z5753 u109 109),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3525,(R Z6761 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z655,Z4803,Z7791,Z655⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5274,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2619,(R Z5964 u75 75),Z2619,Z2619⟩,⟨Z3801,(R Z6875 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4138 u20 20) u84 84),Z7054,(R u1 Z42 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4947 u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1949 u46 46),Z5441,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2954 121),(R Z6328 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4391 u93 93) u109 109),(R Z7275 u75 75),(R u71 Z324 71)⟩,⟨Z1217,(R (R Z5078 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2200,Z5608,Z2200,Z2200⟩,⟨Z3355,Z6644,Z3355,Z3355⟩⟩,⟨⟨Z492,Z4724,Z7603,Z492⟩,⟨Z1455,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1455,Z1455⟩,⟨(R u126 Z2390 126),(R Z5781 u115 115),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,(R Z6790 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z705,Z4829,(R Z7824 u104 104),Z705⟩,⟨Z1712,Z5316,Z1712,Z1712⟩,⟨Z2720,Z6032,Z2720,Z2720⟩,⟨Z3854,Z6893,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7078 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4971 u93 93) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5476 u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4443,(R Z7303 u80 80),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z5636,Z2242,Z2242⟩,⟨Z3427,Z6713,Z3427,Z3427⟩⟩,⟨⟨Z557,(R (R Z4753 u20 20) u84 84),Z7656,Z557⟩,⟨(R u62 Z1518 62),(R Z5203 u115 115),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2449 u109 109),(R Z5820 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3689,Z6816,Z3689,Z3689⟩⟩,⟨⟨Z770,(R Z4864 u117 117),(R Z7847 u104 104),Z770⟩,⟨(R (R Z1815 u100 100) u115 115),Z5345,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u62 Z2781 62),Z6108,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,Z6923,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4019 u109 109),Z6973,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4906 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1836 36),(R Z5385 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z6200 u75 75),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z259,Z4275,(R (R Z7194 u75 75) u80 80),Z259⟩,⟨(R u7 Z1135 7),(R (R Z5031 u109 109) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z5540 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6484,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4591 u109 109),(R (R Z7439 u80 80) u104 104),(R Z436 u75 75)⟩,⟨(R u28 Z1351 28),(R (R Z5125 u20 20) u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u36 Z2262 36),(R Z5729 u109 109),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3489,Z6744,Z3489,Z3489⟩⟩,⟨⟨Z618,Z4782,Z7732,Z618⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z5898,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z6859,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4091 u109 109),Z7026,(R u65 Z30 65)⟩,⟨(R u114 Z909 114),Z4927,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1920 u117 117),(R Z5424 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6276 u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z298,(R Z4339 u109 109),(R Z7258 u75 75),Z298⟩,⟨(R u71 Z1172 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R (R Z5577 u93 93) u115 115) u117 117),Z2173,Z2173⟩,⟨Z3321,(R Z6584 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z480,(R Z4637 u109 109),(R Z7486 u80 80),Z480⟩,⟨(R u28 Z1401 28),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2294 u100 100),Z5758,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3550,Z6766,Z3550,Z3550⟩⟩,⟨⟨(R Z676 u46 46),(R Z4808 u115 115),Z7799,(R Z676 u46 46)⟩,⟨(R u1 Z1677 1),Z5282,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2631,Z5980,Z2631,Z2631⟩,⟨Z3808,Z6879,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4152 u20 20) u84 84),Z7060,(R u65 Z65 65)⟩,⟨Z1023,(R Z4952 u93 93),Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5459 u115 115),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),(R Z6341 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4407 u93 93) u117 117),(R (R Z7286 u75 75) u104 104),(R u71 Z328 71)⟩,⟨Z1228,(R (R (R Z5083 u20 20) u84 84) u115 115),Z1228,Z1228⟩,⟨Z2210,Z5614,Z2210,Z2210⟩,⟨Z3375,Z6664,Z3375,Z3375⟩⟩,⟨⟨Z518,Z4736,Z7608,Z518⟩,⟨Z1464,(R (R (R Z5184 u20 20) u84 84) u115 115),Z1464,Z1464⟩,⟨(R Z2396 u109 109),(R (R Z5792 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3644,Z6799,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),Z4849,Z7828,(R u7 Z714 7)⟩,⟨(R u114 Z1746 114),Z5320,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2729,Z6048,Z2729,Z2729⟩,⟨Z3861,Z6897,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4180 u20 20) u84 84),Z7115,(R Z162 u20 20)⟩,⟨Z1079,(R Z4977 u93 93),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R (R Z5484 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6416,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4459,(R Z7338 u104 104),(R u7 Z344 7)⟩,⟨(R Z1282 u93 93),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,(R Z5647 u117 117),Z2246,Z2246⟩,⟨Z3443,Z6718,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4758 u20 20) u84 84),(R Z7668 u104 104),(R u28 Z563 28)⟩,⟨Z1554,(R Z5208 u93 93),Z1554,Z1554⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5830 u109 109) u115 115),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3710,(R Z6824 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z777,Z4869,Z7852,Z777⟩,⟨(R u36 Z1820 36),Z5363,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2825,Z6124,Z2825,Z2825⟩,⟨Z3884,(R Z6927 u104 104),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4038,(R Z6977 u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4911 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1842 36),(R Z5394 u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2884,(R (R Z6216 u75 75) u104 104),Z2884,Z2884⟩⟩,⟨⟨Z270,(R Z4283 u109 109),(R Z7203 u75 75),Z270⟩,⟨(R u7 Z1143 7),(R Z5037 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6500,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z456,Z4596,(R (R Z7456 u80 80) u104 104),Z456⟩,⟨Z1359,(R (R Z5141 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2274,Z5735,Z2274,Z2274⟩,⟨Z3501,(R Z6751 u75 75),Z3501,Z3501⟩⟩,⟨⟨Z625,Z4789,Z7775,Z625⟩,⟨(R u28 Z1612 28),Z5261,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2590 114),Z5922,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3760,(R Z6864 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4126 u20 20) u84 84),Z7032,(R u65 Z34 65)⟩,⟨Z935,(R Z4933 u117 117),Z935,Z935⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨(R u57 Z2936 57),Z6292,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4356 u117 117),(R Z7264 u75 75),(R u7 Z314 7)⟩,⟨Z1182,(R (R (R Z5068 u20 20) u84 84) u115 115),Z1182,Z1182⟩,⟨(R Z2183 u122 122),(R (R Z5582 u93 93) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3326,Z6596,Z3326,Z3326⟩⟩,⟨⟨Z484,(R Z4659 u117 117),(R Z7547 u104 104),Z484⟩,⟨(R u28 Z1410 28),(R (R Z5162 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2313,(R Z5765 u109 109),Z2313,Z2313⟩,⟨Z3583,Z6778,Z3583,Z3583⟩⟩,⟨⟨Z685,(R Z4815 u93 93),(R Z7808 u104 104),Z685⟩,⟨(R u65 Z1694 65),(R (R Z5288 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2638,Z6000,Z2638,Z2638⟩,⟨Z3827,(R Z6884 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7067,(R u65 Z69 65)⟩,⟨Z1038,(R Z4958 u109 109),Z1038,Z1038⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5465 u109 109),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6356,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4416 u93 93),(R Z7290 u75 75),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2220,(R Z5620 u115 115),Z2220,Z2220⟩,⟨Z3384,(R Z6677 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z548,Z4742,Z7622,Z548⟩,⟨(R Z1472 u61 61),(R (R Z5190 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2407 63),(R Z5798 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3653,Z6805,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z722 7),(R Z4854 u115 115),(R Z7834 u104 104),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),(R Z5333 u93 93),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2738,Z6068,Z2738,Z2738⟩,⟨Z3868,(R Z6905 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4184 u20 20) u84 84),(R Z7153 u104 104),(R (R Z191 u84 84) u100 100)⟩,⟨Z1098,Z4984,Z1098,Z1098⟩,⟨(R u71 Z2022 71),Z5492,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R Z6432 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4536 u115 115),Z7366,(R (R Z386 u80 80) u104 104)⟩,⟨Z1322,(R (R (R (R Z5110 u20 20) u84 84) u93 93) u115 115),Z1322,Z1322⟩,⟨(R u36 Z2250 36),(R Z5712 u115 115),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3451,Z6725,Z3451,Z3451⟩⟩,⟨⟨Z587,(R (R (R Z4763 u20 20) u84 84) u115 115),Z7683,Z587⟩,⟨(R u63 Z1560 63),Z5219,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2463,(R Z5844 u115 115),Z2463,Z2463⟩,⟨Z3716,Z6832,Z3716,Z3716⟩⟩,⟨⟨Z782,(R Z4876 u109 109),Z782,Z782⟩,⟨(R u36 Z1824 36),(R Z5369 u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2829,Z6144,Z2829,Z2829⟩,⟨Z3975,(R Z6932 u80 80),Z3975,Z3975⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R Z6939 u80 80),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4886,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z5375,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2839 63),(R Z6172 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,Z7168,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5010,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),(R (R Z5513 u93 93) u109 109),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3071,Z6460,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),Z4556,(R Z7398 u80 80),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z5117 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2255,Z5718,Z2255,Z2255⟩,⟨Z3469,(R Z6731 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),Z4773,(R Z7707 u104 104),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,⟨Z1585,(R (R Z5231 u93 93) u117 117),Z1585,Z1585⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5864 u115 115) u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,Z6852,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4063,Z7007,(R u65 Z23 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R (R Z4917 u20 20) u84 84) u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1888,(R Z5410 u115 115),Z1888,Z1888⟩,⟨(R Z2900 u64 64),Z6244,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z291,(R Z4315 u93 93),(R Z7220 u75 75),Z291⟩,⟨(R u71 Z1158 71),(R Z5052 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),(R (R (R Z5561 u93 93) u109 109) u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6520,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z470,Z4614,(R (R Z7463 u80 80) u104 104),Z470⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5148 u20 20) u84 84),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2284,(R Z5747 u117 117),Z2284,Z2284⟩,⟨Z3521,(R Z6758 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z652,Z4796,Z7783,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5269 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2610 114) u122 122),Z5950,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3786,(R Z6869 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u20 20) u84 84),(R Z7046 u75 75),(R u1 Z39 1)⟩,⟨Z943,Z4942,Z943,Z943⟩,⟨Z1931,(R Z5438 u115 115),Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z6316 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4380 u93 93),(R Z7271 u75 75),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5074 u20 20) u84 84) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,(R Z5604 u117 117),Z2189,Z2189⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨Z489,(R Z4704 u115 115),Z7598,Z489⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R Z2321 u61 61),Z5772,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3595,(R Z6787 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4824 u93 93),Z7814,(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5308 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2683 36),Z6020,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3835,Z6889,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4172 u20 20) u84 84) u115 115),(R Z7074 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4966 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6380,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4439 u109 109),(R Z7299 u80 80),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u75 75),(R (R Z5628 u109 109) u117 117),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3422,Z6700,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z554 28),Z4749,Z7627,(R u28 Z554 28)⟩,⟨(R u62 Z1513 62),Z5199,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2432,(R Z5812 u117 117),Z2432,Z2432⟩,⟨Z3672,Z6812,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z751 71),(R Z4860 u109 109),(R Z7844 u104 104),(R u71 Z751 71)⟩,⟨Z1802,Z5342,Z1802,Z1802⟩,⟨(R Z2745 u61 61),Z6092,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3877,Z6918,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,Z6963,(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4898 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),Z5380,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z6188 u75 75),(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u93 93),(R Z7179 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5021 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2049 36),(R Z5519 u93 93),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z6476 u104 104),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R (R Z7418 u80 80) u104 104),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),(R (R (R Z5122 u20 20) u84 84) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2259 36),(R Z5725 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3473,Z6741,Z3473,Z3473⟩⟩,⟨⟨Z606,(R Z4779 u115 115),Z7727,Z606⟩,⟨(R (R Z1603 u93 93) u127 127),Z5240,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z5886 u75 75),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3739,Z6856,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4077,Z7020,(R u65 Z27 65)⟩,⟨(R u114 Z899 114),Z4922,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1897,(R Z5421 u93 93),Z1897,Z1897⟩,⟨Z2911,Z6264,Z2911,Z2911⟩⟩,⟨⟨Z295,Z4328,(R Z7224 u75 75),Z295⟩,⟨(R u71 Z1167 71),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R (R Z5567 u93 93) u115 115),Z2164,Z2164⟩,⟨Z3318,Z6573,Z3318,Z3318⟩⟩,⟨⟨Z477,(R (R Z4632 u109 109) u115 115),(R (R Z7480 u80 80) u104 104),Z477⟩,⟨(R u28 Z1397 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2291,Z5754,Z2291,Z2291⟩,⟨Z3531,(R Z6762 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z657,Z4804,Z7792,Z657⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨Z2620,Z5968,Z2620,Z2620⟩,⟨Z3803,(R Z6876 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4139 u20 20) u84 84),Z7055,(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4948 u117 117),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1950 u46 46),Z5455,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2955 121),(R (R Z6329 u80 80) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4392 u93 93) u109 109),(R (R Z7278 u75 75) u104 104),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5079 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2204,(R Z5609 u109 109),Z2204,Z2204⟩,⟨Z3357,Z6652,Z3357,Z3357⟩⟩,⟨⟨Z503,(R (R Z4733 u20 20) u84 84),Z7604,Z503⟩,⟨Z1458,(R (R Z5175 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u126 Z2391 126),(R Z5783 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z6791 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z707 7),(R Z4830 u109 109),(R Z7825 u104 104),(R u7 Z707 7)⟩,⟨(R u36 Z1723 36),Z5317,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2722,(R Z6036 u75 75),Z2722,Z2722⟩,⟨Z3858,Z6894,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4177 u20 20) u84 84),(R Z7079 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z4972 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5478,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4450 u115 115),Z7324,(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R (R Z5099 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,(R (R Z5643 u115 115) u117 117),Z2243,Z2243⟩,⟨Z3428,(R Z6714 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4754 u20 20) u84 84) u93 93),Z7657,(R u28 Z558 28)⟩,⟨(R u62 Z1519 62),(R Z5204 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5821 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3696,Z6817,Z3696,Z3696⟩⟩,⟨⟨Z771,Z4865,(R Z7848 u104 104),Z771⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5347 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u62 Z2786 62),(R Z6112 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3881,Z6924,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4022,Z6974,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1837 36),Z5387,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z6204 u75 75),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4278,(R (R (R Z7197 u75 75) u80 80) u104 104),Z267⟩,⟨(R u7 Z1137 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R (R Z5543 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3192 62),Z6488,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z440,(R Z4592 u109 109),(R Z7440 u80 80),Z440⟩,⟨Z1352,(R (R Z5138 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2269,(R Z5730 u109 109),Z2269,Z2269⟩,⟨Z3495,Z6745,Z3495,Z3495⟩⟩,⟨⟨Z620,Z4784,Z7769,Z620⟩,⟨(R u28 Z1607 28),Z5258,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5906,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3757,Z6860,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R Z7029 u104 104),(R u65 Z31 65)⟩,⟨(R u114 Z910 114),Z4928,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5426 u93 93) u115 115),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6280,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4340 u109 109),(R Z7261 u75 75),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R (R Z5578 u93 93) u115 115),Z2175,Z2175⟩,⟨Z3322,Z6588,Z3322,Z3322⟩⟩,⟨⟨Z481,(R Z4642 u109 109),Z7494,Z481⟩,⟨(R u28 Z1404 28),(R (R Z5158 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2306,Z5759,Z2306,Z2306⟩,⟨Z3564,Z6767,Z3564,Z3564⟩⟩,⟨⟨(R Z677 u46 46),(R Z4809 u117 117),Z7800,(R Z677 u46 46)⟩,⟨(R u1 Z1678 1),Z5283,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,Z5984,Z2632,Z2632⟩,⟨Z3809,Z6880,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4154 u20 20) u84 84),Z7061,(R u65 Z66 65)⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5460 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),(R Z6344 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4408 u93 93) u117 117),(R Z7287 u75 75),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5084 u20 20) u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨Z3376,Z6668,Z3376,Z3376⟩⟩,⟨⟨Z519,(R Z4737 u93 93),Z7612,Z519⟩,⟨(R Z1469 u61 61),(R (R (R Z5185 u20 20) u84 84) u115 115),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2401,(R Z5793 u109 109),Z2401,Z2401⟩,⟨Z3645,Z6800,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z4850,Z7829,(R u7 Z716 7)⟩,⟨(R u114 Z1755 114),(R Z5322 u115 115),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2731,Z6052,Z2731,Z2731⟩,⟨Z3862,Z6898,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4181 u20 20) u84 84),Z7145,(R Z188 u84 84)⟩,⟨Z1080,Z4980,Z1080,Z1080⟩,⟨(R u71 Z2018 71),(R Z5485 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6420,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4519,Z7340,(R u71 Z361 71)⟩,⟨Z1288,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1288,Z1288⟩,⟨(R u36 Z2247 36),(R Z5648 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3445,Z6719,Z3445,Z3445⟩⟩,⟨⟨Z564,(R (R Z4759 u20 20) u84 84),(R Z7680 u104 104),Z564⟩,⟨Z1555,Z5209,Z1555,Z1555⟩,⟨Z2454,(R (R Z5832 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3712,Z6827,Z3712,Z3712⟩⟩,⟨⟨Z779,(R Z4871 u115 115),Z779,Z779⟩,⟨(R u36 Z1821 36),Z5364,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2826,Z6128,Z2826,Z2826⟩,⟨Z3885,Z6928,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,Z6979,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4912 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5395 u109 109),Z1871,Z1871⟩,⟨Z2885,(R Z6224 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z287,(R Z4300 u117 117),(R Z7209 u75 75),Z287⟩,⟨(R u7 Z1145 7),(R (R Z5047 u115 115) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R (R Z5551 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3228 63),Z6508,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z457,(R Z4602 u115 115),(R Z7457 u80 80),Z457⟩,⟨Z1360,(R (R (R Z5143 u20 20) u84 84) u115 115),Z1360,Z1360⟩,⟨Z2275,Z5736,Z2275,Z2275⟩,⟨Z3503,(R Z6752 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),Z4790,(R Z7777 u104 104),(R Z646 u93 93)⟩,⟨Z1614,(R Z5264 u117 117),Z1614,Z1614⟩,⟨(R u114 Z2596 114),Z5926,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3761,Z6865,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4127 u20 20) u84 84),Z7034,Z35⟩,⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R Z6296 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4362,(R Z7265 u75 75),(R u7 Z316 7)⟩,⟨Z1197,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1197,Z1197⟩,⟨(R Z2185 u122 122),Z5598,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨Z485,Z4667,Z7548,Z485⟩,⟨(R u28 Z1413 28),(R (R Z5163 u20 20) u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5766 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3585,(R Z6780 u80 80),Z3585,Z3585⟩⟩,⟨⟨Z687,(R Z4816 u93 93),(R Z7809 u104 104),Z687⟩,⟨(R u65 Z1695 65),(R Z5290 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z6004,Z2666,Z2666⟩,⟨Z3829,Z6885,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u20 20) u84 84),(R Z7068 u80 80),(R u65 Z70 65)⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4427,(R Z7293 u80 80),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R (R Z5089 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2221,(R Z5621 u117 117),Z2221,Z2221⟩,⟨Z3385,(R Z6680 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u28 Z549 28),(R Z4743 u109 109),(R Z7623 u104 104),(R u28 Z549 28)⟩,⟨(R u62 Z1504 62),(R Z5194 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2413 63),Z5799,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3656,Z6806,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z723 7),(R Z4855 u117 117),(R Z7835 u104 104),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R (R Z5336 u93 93) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2740 u61 61),Z6072,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3873,(R Z6909 u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4192,Z7154,(R (R Z192 u84 84) u100 100)⟩,⟨Z1103,(R Z4987 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5499 u115 115) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z6436,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4540 u117 117),(R Z7390 u104 104),Z387⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2251 36),(R Z5713 u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3452,(R Z6726 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z4764 u20 20) u84 84) u117 117),(R Z7700 u104 104),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,⟨(R u63 Z1566 63),(R Z5222 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2472,(R Z5845 u115 115),Z2472,Z2472⟩,⟨Z3718,(R Z6834 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z783,(R (R Z4878 u109 109) u115 115),Z783,Z783⟩,⟨(R u36 Z1825 36),Z5370,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2830 63),Z6148,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z6933 u80 80),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R Z6940 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4887,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1830 36),(R Z5377 u115 115),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2840 63),(R (R Z6176 u75 75) u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),Z7170,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5016 u115 115),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2044,(R Z5514 u93 93),Z2044,Z2044⟩,⟨(R u28 Z3081 28),Z6464,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4559 u109 109),(R Z7411 u80 80),(R u1 Z405 1)⟩,⟨(R u28 Z1342 28),(R (R Z5118 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u36 Z2256 36),(R Z5720 u115 115),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3470,Z6732,Z3470,Z3470⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4774,(R Z7713 u104 104),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1600 u93 93),(R Z5233 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2481,(R Z5866 u115 115),Z2481,Z2481⟩,⟨Z3735,Z6853,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4069,(R Z7011 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z4918 u20 20) u84 84),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1893,(R Z5413 u117 117),Z1893,Z1893⟩,⟨(R Z2902 u64 64),Z6248,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z292,(R Z4316 u93 93),(R Z7221 u75 75),Z292⟩,⟨(R u71 Z1161 71),Z5054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6524,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z472,Z4616,(R (R Z7469 u80 80) u104 104),Z472⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2287,(R Z5748 u117 117),Z2287,Z2287⟩,⟨Z3522,(R (R Z6759 u75 75) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z653,Z4797,(R Z7787 u104 104),Z653⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5270,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z5956,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3787,Z6870,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7048 u75 75) u104 104),(R u1 Z40 1)⟩,⟨Z954,(R Z4944 u109 109),Z954,Z954⟩,⟨Z1937,(R Z5439 u117 117),Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6320 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4383 u93 93),(R (R Z7273 u75 75) u104 104),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5075 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2196,Z5605,Z2196,Z2196⟩,⟨Z3352,Z6632,Z3352,Z3352⟩⟩,⟨⟨Z490,(R Z4712 u117 117),Z7601,Z490⟩,⟨Z1449,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1449,Z1449⟩,⟨(R u126 Z2386 126),(R (R Z5779 u115 115) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R (R Z6788 u80 80) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z703 u94 94),Z4827,Z7822,(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z5310,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2703 114),Z6024,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3837,Z6890,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4173 u20 20) u84 84) u117 117),(R Z7075 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5473 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6384 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4440 u109 109),(R Z7300 u80 80),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R (R Z5095 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2240 u75 75),(R Z5629 u109 109),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3424,Z6708,Z3424,Z3424⟩⟩,⟨⟨Z555,(R (R Z4751 u20 20) u84 84),Z7630,Z555⟩,⟨(R u62 Z1515 62),(R Z5200 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2434,(R (R Z5818 u109 109) u115 115),Z2434,Z2434⟩,⟨Z3675,(R Z6813 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4861,(R Z7845 u104 104),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z1813 u100 100),Z5343,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 Z2774 62),Z6100,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3878,Z6919,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4011,Z6965,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4904 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1834 36),(R Z5382 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z6192 u75 75),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4263,(R (R Z7189 u75 75) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5024 u115 115),Z1129,Z1129⟩,⟨Z2054,(R (R Z5534 u93 93) u109 109),Z2054,Z2054⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6477,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R Z7425 u80 80),(R u65 Z430 65)⟩,⟨(R u28 Z1347 28),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2260 36),(R (R Z5727 u109 109) u115 115),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3475,Z6742,Z3475,Z3475⟩⟩,⟨⟨Z609,(R Z4780 u117 117),Z7728,Z609⟩,⟨(R Z1604 u127 127),(R Z5242 u115 115),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5890,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3741,Z6857,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R Z7022 u104 104),(R u65 Z28 65)⟩,⟨Z907,(R Z4923 u93 93),Z907,Z907⟩,⟨Z1898,(R Z5422 u93 93),Z1898,Z1898⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z6268,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z296,Z4330,(R Z7225 u75 75),Z296⟩,⟨(R u71 Z1169 71),(R (R Z5060 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2167,(R (R Z5568 u93 93) u117 117),Z2167,Z2167⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨Z478,(R (R Z4633 u109 109) u117 117),(R (R Z7481 u80 80) u104 104),Z478⟩,⟨(R u28 Z1398 28),(R (R Z5154 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2292 u100 100),(R Z5756 u115 115),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3545,(R Z6763 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z663,(R Z4805 u109 109),Z7793,Z663⟩,⟨(R u1 Z1666 1),(R Z5277 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z5972 u80 80),Z2623,Z2623⟩,⟨Z3805,(R Z6877 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4140 u20 20) u84 84),Z7056,(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z4949,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1957,(R Z5456 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R (R Z6332 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4393 u93 93),(R (R Z7283 u75 75) u104 104),(R u71 Z326 71)⟩,⟨Z1223,(R (R (R Z5080 u20 20) u84 84) u109 109),Z1223,Z1223⟩,⟨Z2206,Z5610,Z2206,Z2206⟩,⟨Z3372,(R Z6656 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z514,Z4734,Z7605,Z514⟩,⟨Z1459,(R (R Z5176 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u126 Z2393 126),(R Z5784 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R Z6792 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),Z4835,(R Z7826 u104 104),(R u7 Z710 7)⟩,⟨Z1743,Z5318,Z1743,Z1743⟩,⟨Z2723,Z6040,Z2723,Z2723⟩,⟨Z3859,Z6895,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4178 u20 20) u84 84),(R Z7081 u80 80),Z141⟩,⟨Z1077,(R (R Z4975 u93 93) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5481 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6408,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4455 u117 117),Z7326,(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),(R Z5644 u115 115),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3430,Z6715,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4755 u20 20) u84 84),Z7658,(R u28 Z560 28)⟩,⟨(R u62 Z1520 62),Z5205,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5828 u109 109) u115 115) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3707,Z6818,Z3707,Z3707⟩⟩,⟨⟨Z773,Z4866,Z7849,Z773⟩,⟨(R Z1817 u115 115),(R Z5348 u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 Z2787 62),Z6116,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3882,Z6925,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4023,Z6975,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4908 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1838 36),(R (R Z5392 u109 109) u115 115),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2878,(R Z6208 u75 75),Z2878,Z2878⟩⟩,⟨⟨Z268,Z4279,(R (R Z7198 u75 75) u80 80),Z268⟩,⟨(R u7 Z1139 7),(R Z5033 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5544 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6492,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z452,Z4594,(R Z7453 u80 80),Z452⟩,⟨Z1353,(R (R Z5139 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2271,(R Z5733 u115 115),Z2271,Z2271⟩,⟨Z3498,(R Z6748 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4785 u93 93),(R Z7771 u104 104),Z621⟩,⟨Z1608,Z5259,Z1608,Z1608⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5910,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3758,Z6861,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R Z7030 u104 104),(R u65 Z32 65)⟩,⟨(R Z911 u84 84),(R Z4929 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6284,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R Z7262 u75 75),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R (R Z5579 u93 93) u115 115),Z2177,Z2177⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩,⟨⟨Z482,(R Z4654 u115 115),(R Z7496 u104 104),Z482⟩,⟨(R u28 Z1406 28),(R (R (R Z5160 u20 20) u84 84) u115 115),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2308,(R Z5761 u109 109),Z2308,Z2308⟩,⟨Z3570,(R Z6774 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z678 u46 46),Z4810,Z7801,(R Z678 u46 46)⟩,⟨(R u65 Z1689 65),(R Z5285 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z5988,Z2634,Z2634⟩,⟨Z3823,Z6881,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4156 u20 20) u84 84),(R Z7063 u104 104),(R u65 Z67 65)⟩,⟨Z1027,Z4955,Z1027,Z1027⟩,⟨(R (R Z1974 u104 104) u118 118),Z5461,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6348 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4411 u93 93),(R Z7288 u75 75),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5085 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2213,(R Z5617 u109 109),Z2213,Z2213⟩,⟨Z3378,Z6672,Z3378,Z3378⟩⟩,⟨⟨Z546,Z4740,(R Z7613 u104 104),Z546⟩,⟨(R Z1470 u61 61),(R (R (R Z5187 u20 20) u84 84) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2402,(R Z5794 u109 109),Z2402,Z2402⟩,⟨Z3647,(R Z6801 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z719 7),(R Z4851 u109 109),Z7830,(R u7 Z719 7)⟩,⟨Z1756,Z5324,Z1756,Z1756⟩,⟨Z2732,Z6056,Z2732,Z2732⟩,⟨Z3863,Z6899,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4182 u20 20) u84 84),Z7146,(R Z189 u100 100)⟩,⟨Z1082,Z4981,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5486 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6424,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4523 u109 109),Z7342,(R u71 Z363 71)⟩,⟨(R u28 Z1302 28),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨Z3446,Z6723,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4760 u20 20) u84 84) u109 109),(R Z7681 u104 104),(R u28 Z565 28)⟩,⟨(R u63 Z1557 63),Z5211,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2459,(R (R Z5833 u109 109) u117 117),Z2459,Z2459⟩,⟨Z3713,Z6828,Z3713,Z3713⟩⟩,⟨⟨Z780,(R Z4872 u117 117),Z780,Z780⟩,⟨(R u36 Z1822 36),(R Z5365 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2827 63),Z6136,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3886,Z6929,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4052 u20 20) u84 84),Z6981,(R u65 Z20 65)⟩,⟨Z864,(R (R (R Z4913 u20 20) u84 84) u109 109),Z864,Z864⟩,⟨Z1876,(R Z5398 u115 115),Z1876,Z1876⟩,⟨Z2888,(R Z6232 u75 75),Z2888,Z2888⟩⟩,⟨⟨Z288,Z4306,(R Z7214 u75 75),Z288⟩,⟨(R u7 Z1146 7),(R Z5048 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z5552 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3229 63),Z6512,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z459,(R Z4603 u115 115),(R Z7458 u80 80),Z459⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2278,(R (R Z5743 u115 115) u117 117),Z2278,Z2278⟩,⟨Z3505,(R Z6755 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4791 u109 109),Z7778,(R (R Z649 u93 93) u109 109)⟩,⟨(R u28 Z1617 28),Z5265,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u114 Z2602 114),Z5930,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3762,Z6866,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4128 u20 20) u84 84),Z7036,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4937,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1927,Z5434,Z1927,Z1927⟩,⟨(R u57 Z2940 57),(R Z6300 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4371 u93 93),(R Z7266 u75 75),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R (R Z5070 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2186 u122 122),Z5599,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3333,Z6604,Z3333,Z3333⟩⟩,⟨⟨Z486,Z4668,(R Z7557 u104 104),Z486⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5769 u115 115),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3589,(R Z6784 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z696,(R (R Z4818 u93 93) u109 109),(R Z7810 u104 104),Z696⟩,⟨(R u65 Z1698 65),(R Z5294 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6008,Z2671,Z2671⟩,⟨Z3830,(R Z6886 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4164 u20 20) u84 84),(R Z7069 u80 80),(R u65 Z71 65)⟩,⟨Z1046,(R Z4961 u115 115),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5468 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6368,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z334,Z4428,(R Z7294 u80 80),Z334⟩,⟨Z1235,(R (R Z5091 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2223,Z5623,Z2223,Z2223⟩,⟨Z3386,(R Z6684 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4746 u115 115),(R Z7624 u104 104),Z551⟩,⟨(R u62 Z1507 62),Z5195,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2417 63),Z5800,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3661,Z6809,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),Z4856,(R Z7836 u104 104),(R u7 Z725 7)⟩,⟨Z1765,(R Z5337 u93 93),Z1765,Z1765⟩,⟨(R Z2741 u61 61),Z6076,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3874,(R Z6911 u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,(R Z4200 u93 93),Z7155,Z194⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R Z2024 u104 104),(R Z5500 u115 115),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3048 121),Z6440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4544,Z7392,(R u1 Z389 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2252,Z5714,Z2252,Z2252⟩,⟨Z3454,Z6727,Z3454,Z3454⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R (R Z4765 u20 20) u84 84),Z7701,(R (R Z594 u75 75) u80 80)⟩,⟨(R u63 Z1568 63),(R Z5225 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5848 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,Z6848,Z3719,Z3719⟩⟩,⟨⟨Z784,(R (R Z4879 u109 109) u117 117),Z784,Z784⟩,⟨(R u36 Z1826 36),Z5371,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2833 63),(R Z6152 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z6934 u80 80),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R (R Z6941 u80 80) u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R (R Z4894 u115 115) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1831 36),(R Z5378 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2843 63),(R Z6180 u75 75),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R (R Z7173 u75 75) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5018,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2047 36),(R (R Z5517 u93 93) u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3092 u64 64),Z6468,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R Z7414 u80 80),(R u65 Z418 65)⟩,⟨(R u28 Z1343 28),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2257 36),Z5722,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3471,(R Z6733 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z599,Z4775,(R Z7723 u104 104),Z599⟩,⟨(R (R Z1601 u93 93) u127 127),Z5236,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5869 u117 117),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3737,Z6854,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4071,Z7016,(R u65 Z25 65)⟩,⟨Z895,(R (R Z4919 u20 20) u84 84),Z895,Z895⟩,⟨Z1894,(R Z5418 u93 93),Z1894,Z1894⟩,⟨(R Z2903 u64 64),Z6252,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z293,Z4319,(R (R Z7222 u75 75) u104 104),Z293⟩,⟨(R u71 Z1163 71),(R (R Z5057 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u46 46),(R (R Z5563 u93 93) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6532,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R Z4623 u109 109),(R Z7472 u80 80),Z473⟩,⟨(R Z1393 u75 75),(R (R Z5150 u20 20) u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2289 u100 100),Z5750,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3524,(R Z6760 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z654,Z4802,(R Z7788 u104 104),Z654⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5273 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z5960,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3789,(R Z6874 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7050 u75 75),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z4945,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u46 46),Z5440,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6324 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4387 u93 93),(R Z7274 u75 75),(R u71 Z322 71)⟩,⟨Z1212,(R (R Z5077 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2198,Z5606,Z2198,Z2198⟩,⟨Z3353,(R Z6636 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z491,(R Z4716 u117 117),Z7602,Z491⟩,⟨Z1450,(R (R (R Z5173 u20 20) u84 84) u115 115),Z1450,Z1450⟩,⟨(R u126 Z2388 126),(R Z5780 u115 115),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,(R Z6789 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4828,(R Z7823 u104 104),(R (R Z704 u80 80) u94 94)⟩,⟨Z1706,Z5314,Z1706,Z1706⟩,⟨(R (R (R Z2717 u84 84) u100 100) u115 115),Z6028,(R (R (R Z2717 u84 84) u100 100) u115 115),(R (R (R Z2717 u84 84) u100 100) u115 115)⟩,⟨Z3840,Z6892,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R Z7077 u80 80) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4969 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5474,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6392,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4441,(R (R Z7302 u80 80) u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2241 u75 75),(R Z5630 u109 109),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3425,Z6712,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4752 u20 20) u84 84),(R Z7655 u104 104),(R u28 Z556 28)⟩,⟨(R u62 Z1516 62),Z5201,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3677,Z6814,Z3677,Z3677⟩⟩,⟨⟨Z762,(R Z4863 u115 115),(R Z7846 u104 104),Z762⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5344 u109 109),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 Z2780 62),(R Z6104 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,Z6920,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4014,(R Z6966 u104 104),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4905 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1835 36),Z5383,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6197 u75 75),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z247,Z4274,(R (R Z7193 u75 75) u80 80),Z247⟩,⟨(R u7 Z1132 7),Z5027,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5535 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6480,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u109 109),(R Z7435 u80 80),(R u65 Z431 65)⟩,⟨(R u28 Z1349 28),(R (R Z5124 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,(R (R Z5728 u109 109) u117 117),Z2261,Z2261⟩,⟨Z3488,(R Z6743 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z615,Z4781,Z7729,Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5243 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z5894 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3754,(R Z6858 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,Z7024,(R u65 Z29 65)⟩,⟨(R u114 Z908 114),Z4924,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1919 u109 109),(R (R Z5423 u93 93) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6272,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z297,Z4334,(R Z7226 u75 75),Z297⟩,⟨(R u71 Z1171 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z5570 u93 93),Z2171,Z2171⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩,⟨⟨Z479,(R (R Z4635 u109 109) u117 117),(R Z7483 u80 80),Z479⟩,⟨(R u28 Z1400 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2293 u100 100),(R Z5757 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3547,(R Z6764 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z675 u46 46),Z4806,(R Z7798 u104 104),(R Z675 u46 46)⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z5976,Z2626,Z2626⟩,⟨Z3806,Z6878,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u20 20) u84 84),Z7059,(R u65 Z64 65)⟩,⟨(R Z969 u115 115),Z4950,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1968,Z5457,Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z6340 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4405 u93 93) u117 117),(R (R Z7285 u75 75) u104 104),(R u71 Z327 71)⟩,⟨Z1224,(R (R Z5081 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2207,(R Z5612 u115 115),Z2207,Z2207⟩,⟨Z3373,Z6660,Z3373,Z3373⟩⟩,⟨⟨Z515,Z4735,(R Z7607 u104 104),Z515⟩,⟨Z1461,(R (R (R (R Z5183 u20 20) u84 84) u115 115) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R (R Z5791 u109 109) u115 115),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,Z6794,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z713 7),Z4836,Z7827,(R u7 Z713 7)⟩,⟨(R u114 Z1744 114),(R Z5319 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2726,(R Z6044 u80 80),Z2726,Z2726⟩,⟨Z3860,(R Z6896 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4179 u20 20) u84 84),Z7109,Z152⟩,⟨Z1078,(R Z4976 u93 93),Z1078,Z1078⟩,⟨(R u7 Z1997 7),(R (R Z5483 u109 109) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6413,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4456 u117 117),(R Z7327 u104 104),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5645 u115 115),Z2245,Z2245⟩,⟨Z3441,(R Z6716 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4757 u20 20) u84 84),(R Z7662 u104 104),(R u28 Z562 28)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨(R Z2452 u127 127),(R (R Z5829 u109 109) u115 115),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3708,Z6822,Z3708,Z3708⟩⟩,⟨⟨Z774,(R Z4868 u109 109),Z7851,Z774⟩,⟨(R u36 Z1819 36),Z5350,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 Z2792 62),Z6120,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3883,Z6926,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,Z6976,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4910 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1839 36),(R (R Z5393 u109 109) u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2882,(R Z6212 u75 75),Z2882,Z2882⟩⟩,⟨⟨Z269,(R Z4282 u109 109),(R (R Z7199 u75 75) u80 80),Z269⟩,⟨(R u7 Z1141 7),(R Z5034 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R (R Z5546 u93 93) u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6497,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z453,Z4595,(R Z7454 u80 80),Z453⟩,⟨Z1358,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2272,(R Z5734 u117 117),Z2272,Z2272⟩,⟨Z3500,(R (R Z6749 u75 75) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z623,Z4788,Z7772,Z623⟩,⟨(R u28 Z1611 28),(R Z5260 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u114 Z2589 114),Z5918,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3759,Z6862,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4124 u20 20) u84 84),Z7031,(R u65 Z33 65)⟩,⟨Z917,Z4930,Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5429 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),Z6288,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4350 u115 115),(R Z7263 u75 75),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5066 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2180,(R (R Z5581 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3325,Z6593,Z3325,Z3325⟩⟩,⟨⟨Z483,(R Z4656 u115 115),Z7535,Z483⟩,⟨(R u28 Z1407 28),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2310,(R (R Z5763 u109 109) u115 115),Z2310,Z2310⟩,⟨Z3581,Z6775,Z3581,Z3581⟩⟩,⟨⟨Z683,Z4811,Z7802,Z683⟩,⟨(R u65 Z1692 65),(R (R Z5287 u109 109) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z5996,Z2635,Z2635⟩,⟨Z3826,Z6882,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4159 u20 20) u84 84) u109 109),Z7064,(R u65 Z68 65)⟩,⟨Z1032,Z4956,Z1032,Z1032⟩,⟨(R Z1975 u118 118),Z5464,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z6352,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4414 u93 93),(R Z7289 u75 75),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R Z5086 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,Z5618,Z2217,Z2217⟩,⟨Z3382,(R Z6673 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z547,Z4741,Z7615,Z547⟩,⟨(R Z1471 u61 61),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2404 63),(R Z5797 u115 115),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3649,Z6802,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),Z4852,Z7831,(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),(R Z5327 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2735,Z6060,Z2735,Z2735⟩,⟨Z3866,Z6900,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4183 u20 20) u84 84),(R Z7147 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1089,(R Z4983 u109 109),Z1089,Z1089⟩,⟨(R u71 Z2021 71),(R Z5489 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6428,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4524 u109 109),Z7364,(R u71 Z366 71)⟩,⟨Z1313,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1313,Z1313⟩,⟨Z2249,Z5710,Z2249,Z2249⟩,⟨Z3447,Z6724,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4761 u20 20) u84 84),Z7682,(R u28 Z566 28)⟩,⟨Z1558,Z5215,Z1558,Z1558⟩,⟨Z2461,(R Z5835 u109 109),Z2461,Z2461⟩,⟨Z3715,Z6831,Z3715,Z3715⟩⟩,⟨⟨Z781,Z4874,Z781,Z781⟩,⟨(R u36 Z1823 36),(R Z5368 u115 115),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2828,Z6140,Z2828,Z2828⟩,⟨Z3974,Z6931,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,Z7003,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R Z4914 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z5401,Z1879,Z1879⟩,⟨Z2897,(R Z6236 u80 80),Z2897,Z2897⟩⟩,⟨⟨Z289,Z4308,(R Z7215 u75 75),Z289⟩,⟨(R u7 Z1148 7),(R Z5049 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u109 109),(R (R Z5555 u93 93) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 Z3230 63),(R Z6513 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z467,(R Z4604 u115 115),(R Z7460 u80 80),Z467⟩,⟨(R Z1389 u92 92),(R (R Z5145 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2280,(R Z5744 u115 115),Z2280,Z2280⟩,⟨Z3517,(R Z6756 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4792,Z7779,(R (R Z650 u93 93) u109 109)⟩,⟨(R u28 Z1623 28),Z5266,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z5934 u104 104),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3763,Z6867,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4130 u20 20) u84 84),(R (R Z7038 u75 75) u80 80),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4938 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,(R Z5435 u109 109),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6304 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4372 u93 93),(R (R Z7267 u75 75) u104 104),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u122 122),(R Z5600 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3335,(R Z6612 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z487,(R (R Z4696 u115 115) u117 117),(R Z7558 u104 104),Z487⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R (R (R Z5167 u20 20) u84 84) u109 109) u115 115),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3591,(R Z6785 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4819 u93 93),Z7812,(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),Z5296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2672 36),(R Z6012 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3831,Z6887,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4170 u20 20) u84 84) u115 115),(R Z7070 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z4962 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z5469 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6372,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4431,(R Z7295 u80 80),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5092 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u75 75),(R Z5625 u109 109),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3388,(R Z6688 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u28 Z552 28),(R Z4747 u117 117),(R Z7625 u104 104),(R u28 Z552 28)⟩,⟨(R u62 Z1509 62),Z5197,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2420 63),(R Z5808 u115 115),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3663,Z6810,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),Z4857,Z7839,(R u71 Z745 71)⟩,⟨(R u36 Z1773 36),(R Z5338 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2743 u61 61),Z6080,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3875,(R (R Z6912 u75 75) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4201,(R Z7158 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5007 u115 115),Z1108,Z1108⟩,⟨(R u36 Z2035 36),(R Z5503 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,Z7393,(R u1 Z392 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u36 Z2253 36),Z5715,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3456,Z6729,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),(R (R Z4766 u20 20) u84 84),Z7703,(R (R (R Z595 u75 75) u80 80) u92 92)⟩,⟨Z1574,(R (R Z5227 u93 93) u109 109),Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),Z5850,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3721,Z6849,Z3721,Z3721⟩⟩,⟨⟨Z811,(R Z4880 u109 109),Z811,Z811⟩,⟨(R u36 Z1827 36),Z5373,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2836 63),Z6160,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z3980 u20 20) u84 84),(R Z6937 u80 80),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40251 ok40251)
