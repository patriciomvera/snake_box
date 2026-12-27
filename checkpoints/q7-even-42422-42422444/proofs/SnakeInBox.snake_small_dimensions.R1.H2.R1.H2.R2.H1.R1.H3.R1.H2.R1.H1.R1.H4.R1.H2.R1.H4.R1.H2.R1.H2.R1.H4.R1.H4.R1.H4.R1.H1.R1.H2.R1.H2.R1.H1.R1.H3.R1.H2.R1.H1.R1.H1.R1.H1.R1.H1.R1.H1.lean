import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24389 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 7305631306099873546252) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 132506252353741) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 9371972910223507357750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 792716001010810902) (lf 7583703081) (lf 7583703081)) (lf 1558297154224275482) (lf 3539291)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341815) (lf 999917875270238240) (lf 4228341815) (lf 4228341815)) (lf 55531981545509) (lf 125353654517784)) (node (node (lf 88521223397525) (lf 1044926382142177288) (lf 88521223397525) (lf 88521223397525)) (node (lf 5436383241) (lf 7674737351848366751806) (lf 5436383241) (lf 5436383241)) (lf 132506722107568) (lf 1144014369366392856))) (node (node (node (lf 1335435) (lf 139649252048936) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 7674701295563557027852) (lf 128104984289417) (lf 128104984289417)) (lf 14295916739) (lf 3195179)) (node (node (lf 647215) (lf 9371981919621785370682) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 6125039693076896153626) (lf 12282405043) (lf 12282405043)) (lf 69825364451415) (lf 3457383)) (node (node (lf 954862087049461892) (lf 118758665265194) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228259873) (lf 882809985133166628) (lf 4228259873) (lf 4228259873)) (lf 128108608643271) (lf 11543863340)) (node (node (lf 6375596055) (lf 7453367386077380771848) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 972891881875308612) (lf 129207314768067) (lf 129207314768067)) (lf 8523800679) (lf 14362001432))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 6272586620770541846548) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 118761551708356) (lf 3522881)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (node (lf 3691307031) (lf 972886381498515482) (lf 3691307031) (lf 3691307031)) (lf 1144037465621479630) (lf 3506547)) (node (node (lf 1677910037) (lf 5534689829625983565832) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 7010555475006696325162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131957033566376) (lf 1144016569262653498)) (node (node (lf 15033704604) (lf 6272559594774731063308) (lf 15033704604) (lf 15033704604)) (lf 114912724033677) (lf 17114579134) (lf 6346436651858344083484))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449485359) (lf 7674701299961603538964) (lf 7449485359) (lf 7449485359)) (lf 122609976533143) (lf 3490125)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 7231979448788838760480) (lf 34638576050203) (lf 34638576050203)) (lf 123709555343520) (lf 3441023)) (node (node (lf 120409073885339) (lf 7231844327605877866504) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026937276495052932) (lf 855780693606121520) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826572574767) (lf 1026906483658555416)) (node (node (lf 88255274414894044227608580) (lf 7453160222693544607756) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 7449862223) (lf 3326221) (lf 102265050841116)))) (node (node (node (node (lf 548875) (lf 100066832859176) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 118756651335692) (lf 2751782949) (lf 2751782949)) (lf 1080987069898670284) (lf 3490077)) (node (node (lf 112711552868493) (lf 131953610063926) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 7674701301061115166742) (lf 132503030849705) (lf 132503030849705)) (lf 122610245001371) (lf 3408225)) (node (node (lf 46732801155093) (lf 666609718516678668) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705591) (lf 792724797103849508) (lf 69823216705591) (lf 69823216705591)) (lf 1603345245796859940) (lf 1138712)) (node (node (lf 88521223348365) (lf 7305703361494888349704) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979623499) (lf 1044946176975650878) (lf 58829979623499) (lf 58829979623499)) (lf 958515) (lf 1144016568389681176))) (node (node (node (lf 1597603) (lf 102266124582956) (lf 1597603) (lf 1597603)) (node (lf 1044931881915957384) (lf 972886380558991372) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430134419) (lf 3178801)) (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 7231844337501482516506) (lf 12550856883) (lf 12550856883)) (lf 123710025195735) (lf 3457387)) (node (node (lf 47830836387863) (lf 118761215402064) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 118761215098916) (lf 4765294659) (lf 4765294659)) (lf 127558852821190) (lf 12080701492)) (node (node (lf 2214846493) (lf 972886380290555912) (lf 2214846493) (lf 2214846493)) (node (lf 8634058123378647646346) (lf 127556503060548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986798647) (lf 1053962166686400536))) (node (node (node (lf 882786900221427845) (lf 9371783757939645825076) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26941055131685) (lf 972862191839690772) (lf 26941055131685) (lf 26941055131685)) (lf 1761367) (lf 3260743)) (node (node (lf 5436219409) (lf 131955623329876) (lf 5436219409) (lf 5436219409)) (node (lf 104465887019174) (lf 118757591466010) (lf 104465887019174) (lf 104465887019174)) (lf 193520556818512) (lf 3187075)) (node (node (lf 2214797333) (lf 972858892499451912) (lf 2214797333) (lf 2214797333)) (node (lf 6778691653) (lf 7231979454286396899370) (lf 6778691653) (lf 6778691653)) (lf 1630363545429098538) (lf 14630871130)) (node (node (lf 2885984291) (lf 7305577262904345001996) (lf 2885984291) (lf 2885984291)) (lf 112713499443340) (lf 3252619) (lf 7527046286976412385308))) (node (node (node (lf 92368171745412) (lf 139650057355316) (lf 92368171745412) (lf 92368171745412)) (node (lf 4228243495) (lf 972886381095862292) (lf 4228243495) (lf 4228243495)) (lf 999917878962077846) (lf 3424597)) (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (node (lf 12819325099) (lf 1044939577892519968) (lf 12819325099) (lf 12819325099)) (lf 7181492323) (lf 85770966892568)) (node (node (lf 981886983818403978) (lf 8191075019440519381000) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 6912925767) (lf 7674737344151785357360) (lf 6912925767) (lf 6912925767)) (lf 110621361578709332299202606) (lf 11274616856)) (node (node (lf 88859811120685952419553286) (lf 6125012663782550487052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13893198023) (lf 3260687) (lf 116558702215196)))) (node (node (node (node (lf 1106053) (lf 8486466136592473571368) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 972870987395973132) (lf 2751782921) (lf 2751782921)) (lf 1080987069898670224) (lf 3227941)) (node (node (lf 7526974222789667537028) (lf 116560715481146) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 797232803100295312) (lf 7674728322658879438870) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410617757850) (lf 3375461)) (node (node (lf 117108525670547) (lf 765694407877148694) (lf 117108525670547) (lf 117108525670547)) (node (lf 140200551833775) (lf 855777391849848868) (lf 140200551833775) (lf 140200551833775)) (lf 15369781444) (lf 810733704162213916)) (node (node (lf 2214846491) (lf 1044931879700398088) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 936853183480332350) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13651122103079349665842) (lf 13690830872))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 127557845483532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1531287650685304900) (lf 3391803)) (node (node (lf 1695879) (lf 123158993305676) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 792718200034066458) (lf 1482805) (lf 1482805)) (lf 140202833862871) (lf 3342703)) (node (node (lf 84023517546408279848181766) (lf 5903588682303826657288) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 7305703377987562766374) (lf 13624713411) (lf 13624713411)) (lf 132506789404901) (lf 1144013270727770164)) (node (node (lf 2214830097) (lf 1044949471886704648) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921869) (lf 127557845958726) (lf 44535388921869) (lf 44535388921869)) (lf 69826438225983) (lf 1080987063388209176))) (node (node (node (lf 581639) (lf 8412670159695316156468) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 7231844334202947633172) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 103367511432038389123694614) (lf 3424585)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 87968312492064) (lf 855784546461073558) (lf 855784546461073558)) (lf 123710025179345) (lf 3416479)) (node (node (lf 32437673631771) (lf 7305586267904576503816) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182403) (lf 7305793452179133595690) (lf 125908377182403) (lf 125908377182403)) (lf 15772434602) (lf 15435874315)) (node (node (lf 15235080355) (lf 8191020978444014092300) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 3178761) (lf 7527082315773431414812))) (node (node (node (lf 352267) (lf 102266795671606) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 5903651740395191353366) (lf 11879702695) (lf 11879702695)) (lf 123159866687700) (lf 3408215)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (node (lf 1532085) (lf 7674728328156437577760) (lf 1532085) (lf 1532085)) (lf 15369789603) (lf 98965106622488)) (node (node (lf 18143888236565) (lf 792708304429416456) (lf 18143888236565) (lf 18143888236565)) (node (lf 963883583311200390) (lf 127557845778480) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723713616) (lf 981883680853491736)) (node (node (lf 127004935774371) (lf 7231817308207136849932) (lf 127004935774371) (lf 127004935774371)) (lf 6510223437) (lf 3162391) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (node (lf 3288670217) (lf 972874285930905612) (lf 3288670217) (lf 3288670217)) (lf 6107603027) (lf 3227943)) (node (node (lf 385041) (lf 123157785346106) (lf 385041) (lf 385041)) (node (lf 1080961228892078224) (lf 972891878788300822) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 69825498701915) (lf 3506533)) (node (node (lf 117110136283269) (lf 118757591523354) (lf 117110136283269) (lf 117110136283269)) (node (lf 139650796011694) (lf 882802288551657508) (lf 139650796011694) (lf 139650796011694)) (lf 13208400242012121219142) (lf 10470121500)) (node (node (lf 2080595991) (lf 7674701293364533772296) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 999903578263633982) (lf 120410282221763) (lf 120410282221763)) (lf 15168323762) (lf 14227767320))) (node (node (node (lf 2483200005) (lf 125355869110316) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 5903633724897170210836) (lf 129205167055019) (lf 129205167055019)) (lf 119311307530437) (lf 3350935)) (node (node (lf 1140957193) (lf 131955086458956) (lf 1140957193) (lf 1140957193)) (node (lf 12148162708) (lf 972874286870429722) (lf 12148162708) (lf 12148162708)) (lf 140202699612367) (lf 3457393)) (node (node (lf 117657878806662) (lf 7231754255613330292744) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161600707) (lf 7231979452087373643814) (lf 14161600707) (lf 14161600707)) (lf 131957033582820) (lf 981886982677020730)) (node (node (lf 6509830169) (lf 5682263784414951669772) (lf 6509830169) (lf 6509830169)) (node (lf 1495239061920055308) (lf 127557846040656) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1720444884026638398) (lf 15435874328))) (node (node (node (lf 1630343) (lf 8412697181293080428596) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 972868788909555732) (lf 1433647) (lf 1433647)) (lf 122610110881943) (lf 3260747)) (node (node (lf 11879587985) (lf 131955757547606) (lf 11879587985) (lf 11879587985)) (node (lf 434217) (lf 7453277327278972731424) (lf 434217) (lf 434217)) (lf 123709958062288) (lf 3539325)) (node (node (lf 85231410240267290920763402) (lf 5903651732698609958920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 118758665207850) (lf 125908377182341) (lf 125908377182341)) (lf 62129856929895) (lf 17046790270)) (node (node (lf 55528357437477) (lf 675616912335618060) (lf 55528357437477) (lf 55528357437477)) (lf 6375989323) (lf 3293449) (lf 98966515908636))) (node (node (node (lf 1400971) (lf 117659958689846) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 972865490508840982) (lf 12819226791) (lf 12819226791)) (lf 15034163412) (lf 3391835)) (node (node (lf 14161240211) (lf 131956697071716) (lf 14161240211) (lf 14161240211)) (node (lf 1482909) (lf 972886381901168672) (lf 1482909) (lf 1482909)) (lf 15772442819) (lf 116557292929048)) (node (node (lf 1279039888305635348) (lf 127552475922440) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8486466157489704943750) (lf 7674728344649111994430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175136976) (lf 1144013269854748696)) (node (node (lf 127005875364007) (lf 6272613637970259607564) (lf 127005875364007) (lf 127005875364007)) (lf 101553901350691461298487312) (lf 3293463) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 8264916056523206393896) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 972865489837752332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709085556881) (lf 3391773)) (node (node (lf 81000834017446539126980612) (lf 126456051843126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 6494019608349008805910) (lf 7583703057) (lf 7583703057)) (lf 1558297154224209946) (lf 3277151)) (node (node (lf 46731190509587) (lf 131957099724906) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341791) (lf 127557845647392) (lf 4228341791) (lf 4228341791)) (lf 1603345245797105732) (lf 128652189450264)) (node (node (lf 10805813403) (lf 6494019600652427411464) (lf 10805813403) (lf 10805813403)) (node (lf 180325276237892) (lf 972886383914434622) (lf 180325276237892) (lf 180325276237892)) (lf 974965) (lf 954865381221548056))) (node (node (node (lf 1597579) (lf 8412526040109193527340) (lf 1597579) (lf 1597579)) (node (lf 96768366002312) (lf 972881982512414732) (lf 96768366002312) (lf 96768366002312)) (lf 14295916691) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 128655343566906) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 6272613645666841002010) (lf 12550840499) (lf 12550840499)) (lf 105784551419033653416149022) (lf 3359083)) (node (node (lf 954862087519248516) (lf 93466340999210) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 401441) (lf 104460987121700) (lf 401441) (lf 401441)) (lf 128108608643239) (lf 954862086109429812)) (node (node (lf 6375858207) (lf 7674728314962298044424) (lf 6375858207) (lf 6375858207)) (node (lf 8043708269824413548682) (lf 1044949475913236548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800663) (lf 1144031961552699416))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 7010456383720266088468) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 118761551708308) (lf 3547567)) (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1044943975536443418) (lf 34638307581975) (lf 34638307581975)) (lf 1144037465621446862) (lf 3539315)) (node (node (lf 18143619768329) (lf 5682263782215928414216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 7305703380186586021930) (lf 1613893) (lf 1613893)) (lf 1925227) (lf 13691347020)) (node (node (lf 123156108116112) (lf 6493920523659648335884) (lf 123156108116112) (lf 123156108116112)) (lf 114362968260804) (lf 17114579134) (lf 8264898035527627112476))) (node (node (node (lf 756683911430455428) (lf 126455917625396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468903) (lf 972881983049285652) (lf 3154468903) (lf 3154468903)) (lf 999917878962176198) (lf 3342673)) (node (node (lf 1543675923) (lf 9371981937213971415130) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 7305766425083811184672) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1859683) (lf 3473791)) (node (node (lf 120409073868947) (lf 7305631303900850290696) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670172895966150788) (lf 7305793455477668479024) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 69826438324327) (lf 10469212184)) (node (node (lf 1368103) (lf 7674521151578461880332) (lf 1368103) (lf 1368103)) (lf 14027448523) (lf 3162383) (lf 112160655638556)))) (node (node (node (node (lf 286739) (lf 102265856147496) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 127552744357900) (lf 22542605918217) (lf 22542605918217)) (lf 1008921229322190992) (lf 3522845)) (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390276241) (lf 972881983183503382) (lf 97318390276241) (lf 97318390276241)) (lf 122060489244874) (lf 3440993)) (node (node (lf 29139004465157) (lf 720652914045222924) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911309487) (lf 909818389160312868) (lf 105015911309487) (lf 105015911309487)) (lf 128108474425541) (lf 139647305891864)) (node (node (lf 10805813389) (lf 7453277314084833198088) (lf 10805813389) (lf 10805813389)) (node (lf 99739700883462732043010058) (lf 909831585716060222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974899) (lf 954875276826345496))) (node (node (node (lf 7158066364012550996100) (lf 112161729380396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555161366664) (lf 8191246158425383026700) (lf 127555161366664) (lf 127555161366664)) (lf 14698569923) (lf 3211569)) (node (node (lf 1433739) (lf 117661435084876) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 7305631313796454940698) (lf 12282388643) (lf 12282388643)) (lf 123710025195727) (lf 3260783)) (node (node (lf 47832447000599) (lf 14496473198) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 15571025956) (lf 5033730115) (lf 5033730115)) (lf 127558852821158) (lf 12080734260)) (node (node (lf 18143888220177) (lf 1044943974328483848) (lf 18143888220177) (lf 18143888220177)) (node (lf 8634058124478159274122) (lf 1044946177512521798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575) (lf 14630469656))) (node (node (node (lf 73735) (lf 8412634130898297126964) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 6272613642368306118676) (lf 26941055131661) (lf 26941055131661)) (lf 52232641372183) (lf 3293511)) (node (node (lf 9731940489) (lf 139652204838996) (lf 9731940489) (lf 9731940489)) (node (lf 104465887019158) (lf 747685501624156192) (lf 104465887019158) (lf 104465887019158)) (lf 193520556818464) (lf 3219847)) (node (node (lf 1677893641) (lf 5903633718300100444168) (lf 1677893641) (lf 1677893641)) (node (lf 55531042086981) (lf 7674701312056231444522) (lf 55531042086981) (lf 55531042086981)) (lf 1630361895557480490) (lf 15033524320)) (node (node (lf 2886000675) (lf 7453151215494289850380) (lf 2886000675) (lf 2886000675)) (lf 114362968211596) (lf 3318163) (lf 7822194192156302082076))) (node (node (node (lf 92368641532038) (lf 7822257256844736544822) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449468967) (lf 972888580119150612) (lf 7449468967) (lf 7449468967)) (lf 999917328870719638) (lf 3490133)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 855771897513099296) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 85771235328024)) (node (node (lf 8043618171440365453450) (lf 1044923083607244808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 972886382974910512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110621361574202983892762670) (lf 11543085080)) (node (node (lf 88859811120685952352403462) (lf 6272586616372495335436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966972619) (lf 3293455) (lf 117658213859356)))) (node (node (node (node (lf 1138821) (lf 117659019165736) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1044928581433901068) (lf 3288670245) (lf 3288670245)) (lf 1080987069898653840) (lf 3309861)) (node (node (lf 7527046286980976582794) (lf 9371900854828492554298) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080961229026328744) (lf 972885281718435862) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 999919527894007962) (lf 3391845)) (node (node (lf 117110136283283) (lf 909809595953266710) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015844192430) (lf 118758664650788) (lf 105015844192430) (lf 105015844192430)) (lf 15571132612) (lf 954848891969896476)) (node (node (lf 2214846487) (lf 792708308590264328) (lf 2214846487) (lf 2214846487)) (node (lf 113813212455107) (lf 999917877283504190) (lf 113813212455107) (lf 113813212455107)) (lf 1859795) (lf 981901273039798296))) (node (node (node (lf 4630585349) (lf 119858310889516) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 118756651941900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531287650685304852) (lf 3440955)) (node (node (lf 1695919) (lf 125358016593996) (lf 1695919) (lf 1695919)) (node (lf 3557187605) (lf 118757590859802) (lf 3557187605) (lf 3557187605)) (lf 140202833862863) (lf 3375473)) (node (node (lf 84023517546408279781031942) (lf 630578717038575624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 972874287675736102) (lf 14161584323) (lf 14161584323)) (lf 128108608659625) (lf 12214919222)) (node (node (lf 53328528777233) (lf 127557845450760) (lf 53328528777233) (lf 53328528777233)) (node (lf 42336231399437) (lf 118760544256070) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640414) (lf 15033171992))) (node (node (node (lf 1122439) (lf 116560312827956) (lf 1122439) (lf 1122439)) (node (lf 11611234445) (lf 7305631310497920057364) (lf 11611234445) (lf 11611234445)) (lf 119311441748167) (lf 3490121)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (node (lf 450613) (lf 6272640670563140157472) (lf 450613) (lf 450613)) (lf 123710025179297) (lf 3441021)) (node (node (lf 32437539397651) (lf 972859992011096072) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377247941) (lf 1044943976610185258) (lf 125908377247941) (lf 125908377247941)) (lf 15772237994) (lf 15436177510)) (node (node (lf 12013887651) (lf 1044916486805815308) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 3211529) (lf 8043591149838238384156))) (node (node (node (lf 614411) (lf 112162400469046) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 972862191973908502) (lf 12819243183) (lf 12819243183)) (lf 123159866687700) (lf 3424599)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (node (lf 1532077) (lf 972885282389524512) (lf 1532077) (lf 1532077)) (lf 15772475619) (lf 98965375057944)) (node (node (lf 18143888236557) (lf 882780298319003656) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177349128326) (lf 127555160883248) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 202317723713584) (lf 1008905279020367896)) (node (node (lf 100617059377319) (lf 7305604284502109274124) (lf 100617059377319) (lf 100617059377319)) (lf 7583965261) (lf 3211543) (lf 8634085118581622439964)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1044931879968833548) (lf 97318121824393) (lf 97318121824393)) (lf 6107619411) (lf 3260711)) (node (node (lf 647185) (lf 125356808634426) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 127557845565462) (lf 1466419) (lf 1466419)) (lf 53332690034719) (lf 3359079)) (node (node (lf 810733704834072708) (lf 855771897982861344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1144019321196298414) (lf 891809487940616228) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13208400242012121219110) (lf 774711504212951080)) (node (node (lf 4228112411) (lf 972881982243979272) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243971) (lf 127556100407358) (lf 129206375243971) (lf 129206375243971)) (lf 958565) (lf 1144030862041055256))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 7010438369321756573716) (lf 129205167022243) (lf 129205167022243)) (lf 119311307530389) (lf 3375425)) (node (node (lf 3288473613) (lf 139651667968076) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 1044931880908357658) (lf 1499191) (lf 1499191)) (lf 140202699579599) (lf 3482023)) (node (node (lf 963870385950048390) (lf 7453115184498247565320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235342531) (lf 855775196047982630) (lf 15235342531) (lf 15235342531)) (lf 1080992019110461608) (lf 1008908580441292858)) (node (node (lf 6509830161) (lf 5903624713299868942348) (lf 6509830161) (lf 6509830161)) (node (lf 114912724082885) (lf 118761215344720) (lf 114912724082885) (lf 114912724082885)) (lf 2089182) (lf 15704342552))) (node (node (node (lf 1122313) (lf 119858847760436) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 972870987932844052) (lf 3288719403) (lf 3288719403)) (lf 119311441649815) (lf 3342667)) (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (node (lf 434201) (lf 972874287273082912) (lf 434201) (lf 434201)) (lf 123709958062240) (lf 3359103)) (node (node (lf 85232590831888008332066826) (lf 972862191034384392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276964839618) (lf 127554758230058) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826572574827) (lf 756690501989793816)) (node (node (lf 55528894341157) (lf 6272568601973985820684) (lf 55528894341157) (lf 55528894341157)) (lf 7449731147) (lf 3178765) (lf 9371756723147742019612))) (node (node (node (lf 1663115) (lf 119858981978166) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8191075027137100775446) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3440987)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417373) (lf 972888580924456992) (lf 1417373) (lf 1417373)) (lf 15772442787) (lf 116557561364504)) (node (node (lf 1279039888305635340) (lf 74774172958728) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436399685) (lf 972885284402790462) (lf 5436399685) (lf 5436399685)) (lf 16175136944) (lf 837769590141796376)) (node (node (lf 6715398561535624495238) (lf 6493974566855176880140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 123709085573325) (lf 3326231) (lf 126454307012636))))) (node (node (node (node (node (lf 155659) (lf 94569274638376) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 1044923083875680268) (lf 1384489) (lf 1384489)) (lf 132505178579089) (lf 3440925)) (node (node (lf 112709673787525) (lf 9371981917422762115126) (lf 112709673787525) (lf 112709673787525)) (node (lf 91882494582086001678942224) (lf 7231979443291280621590) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1558295504352788506) (lf 3318163)) (node (node (lf 29139004497941) (lf 139653681234026) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 118757994119200) (lf 8523341883) (lf 8523341883)) (lf 1603345245797105700) (lf 196615)) (node (node (lf 10537361557) (lf 7010555456314998652936) (lf 10537361557) (lf 10537361557)) (node (lf 180325276237832) (lf 1044943977952362558) (lf 180325276237832) (lf 180325276237832)) (lf 958563) (lf 1053944574500093976))) (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 127555161366694) (lf 855760902396821516) (lf 127555161366694) (lf 127555161366694)) (lf 14698602707) (lf 3309867)) (node (node (lf 1187979) (lf 131953878499386) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 6493974574551758274586) (lf 12148170915) (lf 12148170915)) (lf 105785658228184424664121374) (lf 3391851)) (node (node (lf 1237015) (lf 118760007442494) (lf 1237015) (lf 1237015)) (node (lf 175926021586976) (lf 118760409694244) (lf 175926021586976) (lf 175926021586976)) (lf 128108608413863) (lf 954862086377865268)) (node (node (lf 1318945) (lf 972885280778911752) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 999917877686157380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631) (lf 1008926169741606936))) (node (node (node (lf 13221601413) (lf 7822257255745224917044) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 7231817312605183361044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 117112082825364) (lf 3211591)) (node (node (lf 3288604689) (lf 126458065109076) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 972888580521803802) (lf 105015642841255) (lf 105015642841255)) (lf 1144036915530088654) (lf 3252619)) (node (node (lf 2214797335) (lf 5903624711100845686792) (lf 2214797335) (lf 2214797335)) (node (lf 5704884293) (lf 972874287944171562) (lf 5704884293) (lf 5704884293)) (lf 61030076604459) (lf 14228217940)) (node (node (lf 15033704592) (lf 7010429357724455305228) (lf 15033704592) (lf 15033704592)) (lf 936861435992506508) (lf 3187075) (lf 92369446043676))) (node (node (node (lf 79174032212100) (lf 128654940913716) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 855765300443332628) (lf 4228243499) (lf 4228243499)) (lf 999917878962176150) (lf 3375445)) (node (node (lf 1812111379) (lf 128657491050586) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 7674701306558673305632) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6913040483) (lf 3506559)) (node (node (lf 837755303000948874) (lf 7674566185375712411656) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1026937276964839556) (lf 7674728336952530599984) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110620845065368920025317422) (lf 1144000075715018776)) (node (node (lf 88858040197222780681601030) (lf 972859992279531532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14027448519) (lf 3211535) (lf 8043735265026314502172)))) (node (node (node (node (lf 548899) (lf 112161460944936) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 7010528436916257636364) (lf 3288670247) (lf 3288670247)) (lf 1080978823360118928) (lf 3178789)) (node (node (lf 112711552966797) (lf 112162668904506) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 7305793441184017317910) (lf 132503030833321) (lf 132503030833321)) (lf 122060489244826) (lf 3490145)) (node (node (lf 46732801187861) (lf 792710508083281932) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866551) (lf 127554489204772) (lf 140200551866551) (lf 140200551866551)) (lf 127558718603460) (lf 774704907143184412)) (node (node (lf 10537312397) (lf 7674638242969750470664) (lf 10537312397) (lf 10537312397)) (node (lf 99740291179273090748661770) (lf 972891881472655422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091) (lf 1008918473160097816))) (node (node (node (lf 872488965) (lf 8412670155297269645356) (lf 872488965) (lf 872488965)) (node (lf 58826892337187) (lf 972888579582279692) (lf 58826892337187) (lf 58826892337187)) (lf 14698569875) (lf 3244337)) (node (node (lf 1695883) (lf 119860458373196) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 972865490777276442) (lf 12282388627) (lf 12282388627)) (lf 140202833862875) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 5460866824533992112136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 14496415780) (lf 5033746499) (lf 5033746499)) (lf 127558852591782) (lf 1144013270459334708)) (node (node (lf 2214830105) (lf 7674755336560062316552) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 972891882009526342) (lf 1679437) (lf 1679437)) (lf 3113076) (lf 1144034160575987736))) (node (node (node (lf 188423) (lf 112162266251316) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 6493974571253223391252) (lf 24741897609229) (lf 24741897609229)) (lf 12618104422856248672326) (lf 3342663)) (node (node (lf 10805715085) (lf 119861129461846) (lf 10805715085) (lf 10805715085)) (node (lf 100617260679318) (lf 792721498568949792) (lf 100617260679318) (lf 100617260679318)) (lf 1585320401457250336) (lf 3375485)) (node (node (lf 2214797321) (lf 7010438362724686807048) (lf 2214797321) (lf 2214797321)) (node (lf 117111747289283) (lf 1044939578563608618) (lf 117111747289283) (lf 117111747289283)) (lf 129207851638955) (lf 15301927012)) (node (node (lf 11476983971) (lf 7674512144379207122956) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 3482023) (lf 8412490002516081475612))) (node (node (node (lf 106507) (lf 8412553067204515938358) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 972891878654083092) (lf 7449600047) (lf 7449600047)) (lf 123709622509781) (lf 3539285)) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 7305793446681575456800) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 92361661284363)) (node (node (lf 981886983751221386) (lf 747672307484622856) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 972891880533131312) (lf 127008023044291) (lf 127008023044291)) (lf 1974385) (lf 837768490630152216)) (node (node (lf 96218610196643) (lf 6493947545257412608012) (lf 96218610196643) (lf 96218610196643)) (lf 14966972615) (lf 3326223) (lf 8486484144393913319452)))) (node (node (node (node (lf 1204357) (lf 119858042454056) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 7010555458514021908492) (lf 26940786647049) (lf 26940786647049)) (lf 1728595) (lf 3162407)) (node (node (lf 7527046286980775231620) (lf 117660227125306) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080961229026328720) (lf 7674737329858134196246) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1826911) (lf 3424613)) (node (node (lf 117108525670533) (lf 720660610626617370) (lf 117108525670533) (lf 117108525670533)) (node (lf 139650796044470) (lf 127554757672996) (lf 139650796044470) (lf 139650796044470)) (lf 1892455) (lf 954848892238331932)) (node (node (lf 4228128799) (lf 7231979435594699227144) (lf 4228128799) (lf 4228128799)) (node (lf 120410416455883) (lf 127557845893182) (lf 120410416455883) (lf 120410416455883)) (lf 1859763) (lf 1008922871206674456))) (node (node (node (lf 1409392645) (lf 8634085127377715462188) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 127552744964108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12544308434414017740820) (lf 3506491)) (node (node (lf 927837190414745734) (lf 126457528238156) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557072917) (lf 6494019610548032061466) (lf 3557072917) (lf 3557072917)) (lf 122610245099727) (lf 3408241)) (node (node (lf 118209782145171) (lf 6272523563778688778248) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 1044931881713664038) (lf 15235326147) (lf 15235326147)) (lf 132506789404841) (lf 12214951990)) (node (node (lf 6509830173) (lf 118756383506440) (lf 6509830173) (lf 6509830173)) (node (lf 44535388872717) (lf 127556637278278) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884563640382) (lf 1144037459110920216))) (node (node (node (lf 1237127) (lf 9371900851529957670964) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 972865490374623252) (lf 11879686285) (lf 11879686285)) (lf 119311441748119) (lf 3195211)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (node (lf 450601) (lf 6494019613846566944800) (lf 450601) (lf 450601)) (lf 123710025113761) (lf 3473789)) (node (node (lf 50031738724379) (lf 8191029983444245594120) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 936842188364054570) (lf 117111747289221) (lf 117111747289221)) (lf 129207784521898) (lf 15704612970)) (node (node (lf 15235113123) (lf 666609718046916620) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 3227913) (lf 8264952078723155656732))) (node (node (node (lf 1155211) (lf 116560447045686) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 7010483406417541988374) (lf 11745452199) (lf 11745452199)) (lf 14564376788) (lf 3490135)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (node (lf 1532061) (lf 1044942876427452448) (lf 1532061) (lf 1532061)) (lf 15504007363) (lf 100064886702104)) (node (node (lf 15944730714125) (lf 909801896485879816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575395639430) (lf 7305793463174249873470) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 202317723467824) (lf 1026919677798285336)) (node (node (lf 127005875314855) (lf 972862191302819852) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192781) (lf 3227927) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 128654135607336) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 7231979437793722482700) (lf 128104984289447) (lf 128104984289447)) (lf 14430150867) (lf 3309863)) (node (node (lf 253963) (lf 9371972912422530613306) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 118757323030550) (lf 3959857203) (lf 3959857203)) (lf 69825498701911) (lf 3408231)) (node (node (lf 954848892909928580) (lf 118757994176544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516145) (lf 118759067353124) (lf 516145) (lf 516145)) (lf 13208400238163494748198) (lf 1026913083346157608)) (node (node (lf 6375596059) (lf 1044939576281907208) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 972886384317087812) (lf 129207314784459) (lf 129207314784459)) (lf 958549) (lf 981902372551442456))) (node (node (node (lf 9463472261) (lf 128654404042796) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 972859992816402452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 117112149942421) (lf 3408193)) (node (node (lf 5435957261) (lf 117661971955796) (lf 5435957261) (lf 5435957261)) (node (lf 4228309031) (lf 7231979445490303877146) (lf 4228309031) (lf 4228309031)) (lf 1008928926708973774) (lf 3506545)) (node (node (lf 117659959222406) (lf 7674476113383164837896) (lf 117659959222406) (lf 117659959222406)) (node (lf 14161633475) (lf 972885282792177702) (lf 14161633475) (lf 14161633475)) (lf 128108541542568) (lf 1053944576715079738)) (node (node (lf 10805805200) (lf 666609713080860684) (lf 10805805200) (lf 10805805200)) (node (lf 114912724082829) (lf 127558248759390) (lf 114912724082829) (lf 114912724082829)) (lf 2089150) (lf 16107044888))) (node (node (node (lf 1677795333) (lf 9371927873127721943092) (lf 1677795333) (lf 1677795333)) (node (lf 3288719399) (lf 972874286467776532) (lf 3288719399) (lf 3288719399)) (lf 122609976631495) (lf 3391821)) (node (node (lf 14027202705) (lf 123159932829786) (lf 14027202705) (lf 14027202705)) (node (lf 335897) (lf 1044931881311010848) (lf 335897) (lf 335897)) (lf 123709957996704) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 720650709586149384) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 7231979457584931782704) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826572574823) (lf 810733698323546136)) (node (node (lf 88255274378863047984037892) (lf 6493929530858903093260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6375989319) (lf 3244301) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 1044923084546768918) (lf 3288703017) (lf 3288703017)) (lf 52232909840411) (lf 3473755)) (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (node (lf 102266662387868) (lf 1044946174962384928) (lf 102266662387868) (lf 102266662387868)) (lf 8634112179769926238370) (lf 119856096296984)) (node (node (lf 1279038238836817932) (lf 6494001586253917896712) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294601) (lf 1044942878440718398) (lf 4765294601) (lf 4765294601)) (lf 132506722107568) (lf 954863182198259736)) (node (node (lf 8486285992611741450374) (lf 7010483400919983849484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 132505178595533) (lf 3195163) (lf 128653330300956))))) (node (node (node (node (node (lf 286731) (lf 98967321215016) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 855760899175383052) (lf 26940786663461) (lf 26940786663461)) (lf 132506252353681) (lf 3473693)) (node (node (lf 112710479126669) (lf 128655075131446) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524526761) (lf 7305766419586253045782) (lf 97318524526761) (lf 97318524526761)) (lf 122610245066955) (lf 3375457)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 765703198936973348) (lf 8523341879) (lf 8523341879)) (lf 13134604253569890156580) (lf 1105944)) (node (node (lf 10537361549) (lf 7231916385199915925512) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 891817187206545470) (lf 1663051) (lf 1663051)) (lf 958547) (lf 12482723864))) (node (node (node (lf 1597587) (lf 100067101294636) (lf 1597587) (lf 1597587)) (node (lf 127554691580040) (lf 972885281047347212) (lf 127554691580040) (lf 127554691580040)) (lf 14430134467) (lf 3457325)) (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 7010483408616565243930) (lf 12148170899) (lf 12148170899)) (lf 105785658223678075989245982) (lf 3441003)) (node (node (lf 30238650343447) (lf 104461457276990) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 118760543928356) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 1026919680415924276)) (node (node (lf 18144022470681) (lf 1044942874816839688) (lf 18144022470681) (lf 18144022470681)) (node (lf 8634058124478226456714) (lf 127557845942340) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7986798679) (lf 1035947767908483096))) (node (node (node (lf 13221666949) (lf 102266661453876) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7305604288900155785236) (lf 1417261) (lf 1417261)) (lf 118761551593620) (lf 3227975)) (node (node (lf 5436088337) (lf 128657088397396) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 972891879056736282) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3449251)) (node (node (lf 1677910025) (lf 7010429355525432049672) (lf 1677910025) (lf 1677910025)) (node (lf 6778626117) (lf 1044931881982099498) (lf 6778626117) (lf 6778626117)) (lf 1630363545429098570) (lf 14362435670)) (node (node (lf 2617548835) (lf 7231790286609372577804) (lf 2617548835) (lf 2617548835)) (lf 114362968260748) (lf 3195139) (lf 6641602571436743295004))) (node (node (node (lf 756683911430455428) (lf 131953475846196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468971) (lf 972885281584218132) (lf 7449468971) (lf 7449468971)) (lf 972895731106496662) (lf 3391829)) (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 972881983854592032) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7181475939) (lf 3539327)) (node (node (lf 981870491076804746) (lf 972865489569316872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1630279) (lf 972885283463266352) (lf 1630279) (lf 1630279)) (lf 110621361578709332567638062) (lf 1008898681950502936)) (node (node (lf 88859811084653856798556166) (lf 693631310845132812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14966989007) (lf 3244303) (lf 8412670146501176623132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559507521576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 7453250294686092181516) (lf 26940786663433) (lf 26940786663433)) (lf 8855446076609906966672) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 8412670162993851039802) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030800529) (lf 7453367393773962166294) (lf 132503030800529) (lf 132503030800529)) (lf 122060489179290) (lf 3514795)) (node (node (lf 83417800140907063963435012) (lf 891789699885613068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551866543) (lf 91266847391780) (lf 140200551866543) (lf 140200551866543)) (lf 15571132642) (lf 810733703893778460)) (node (node (lf 720662262378037388) (lf 972874285662470152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385855918090) (lf 1044949475510583358) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987) (lf 1080976068271767576))) (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 972891878117212172) (lf 58827831877675) (lf 58827831877675)) (lf 8043744303020015894674) (lf 3359035)) (node (node (lf 1433735) (lf 8634085144969901506636) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 765696601867190298) (lf 12550824099) (lf 12550824099)) (lf 123710025162959) (lf 3309935)) (node (node (lf 84023517438318590189256710) (lf 5682227753418909384712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 15570157604) (lf 13356277955) (lf 13356277955)) (lf 127008761233574) (lf 1144013269854748683)) (node (node (lf 53328528777241) (lf 972891877848776712) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 1044949476047454278) (lf 44535388921925) (lf 44535388921925)) (lf 2089087) (lf 1026943867054456856))) (node (node (node (lf 319495) (lf 8043735278220454035508) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 7010483405318030360596) (lf 26941055082509) (lf 26941055082509)) (lf 12618104419007622332438) (lf 3408201)) (node (node (lf 11879456909) (lf 9371927891819419615318) (lf 11879456909) (lf 11879456909)) (node (lf 104465886920854) (lf 118757993512992) (lf 104465886920854) (lf 104465886920854)) (lf 193520556703776) (lf 3391869)) (node (node (lf 1269787) (lf 7231799291609604079624) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 855777395071238186) (lf 125907840311491) (lf 125907840311491)) (lf 15772434634) (lf 15301959780)) (node (node (lf 12013854883) (lf 972858892767887372) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 3383707) (lf 94568469331996))) (node (node (node (lf 221195) (lf 8486340043499488362550) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 118757188812820) (lf 11879702699) (lf 11879702699)) (lf 123159866687700) (lf 3359063)) (node (node (lf 14161191059) (lf 128657893703776) (lf 14161191059) (lf 14161191059)) (node (lf 855786745484361882) (lf 7453367399271520305184) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 94567328481304)) (node (node (lf 1286173) (lf 765686706262540296) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 999917876343980080) (lf 127008023109831) (lf 127008023109831)) (lf 62129856716849) (lf 954862082686615576)) (node (node (lf 100616656707747) (lf 7010456379322219577356) (lf 100616656707747) (lf 100616656707747)) (lf 1712209) (lf 3227925) (lf 119857237147676)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 7305703363693911605260) (lf 2751766537) (lf 2751766537)) (lf 5839167571) (lf 3211559)) (node (node (lf 253969) (lf 119859250413626) (lf 253969) (lf 253969)) (node (lf 1080961229026295952) (lf 7674755344256643710998) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 53332690034775) (lf 3457381)) (node (node (lf 117110136348821) (lf 855768599447978010) (lf 117110136348821) (lf 117110136348821)) (node (lf 139650796044462) (lf 855780690384781348) (lf 139650796044462) (lf 139650796044462)) (lf 61029808136231) (lf 10470088732)) (node (node (lf 6375612447) (lf 7305766411889671651336) (lf 6375612447) (lf 6375612447)) (node (lf 129206509478091) (lf 118760007385150) (lf 129206509478091) (lf 129206509478091)) (lf 1728691) (lf 1026937269984591896))) (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715875) (lf 5682272796012252938260) (lf 129204361715875) (lf 129204361715875)) (lf 1531287650685190164) (lf 3522875)) (node (node (lf 1187857) (lf 128656551526476) (lf 1187857) (lf 1187857)) (node (lf 12148170901) (lf 972870988335497242) (lf 12148170901) (lf 12148170901)) (lf 140202699612375) (lf 3441009)) (node (node (lf 100065692762246) (lf 6493884492663606050824) (lf 100065692762246) (lf 100065692762246)) (node (lf 13624729795) (lf 792724801264680998) (lf 13624729795) (lf 13624729795)) (lf 132506789388457) (lf 1144014370239397942)) (node (node (lf 2214797329) (lf 5534689831825006821388) (lf 2214797329) (lf 2214797329)) (node (lf 1495237412451287052) (lf 127557845991498) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1720444884563509310) (lf 15301640216))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (node (lf 96768634470540) (lf 118757188206612) (lf 96768634470540) (lf 96768634470540)) (lf 122610110881991) (lf 3244363)) (node (node (lf 14026940553) (lf 128657222615126) (lf 14026940553) (lf 14026940553)) (node (lf 450585) (lf 972870988738150432) (lf 450585) (lf 450585)) (lf 123709622460577) (lf 3506557)) (node (node (lf 50031738740763) (lf 1044917586049024008) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 127557845729322) (lf 125907840311429) (lf 125907840311429)) (lf 129207784521898) (lf 16107266160)) (node (node (lf 1017911383730471075) (lf 5682272791614206427148) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 5302214727) (lf 3260681) (lf 8412526031313100505116))) (node (node (node (lf 1269899) (lf 9371900852629469298742) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 7231844335302459260950) (lf 12819226795) (lf 12819226795)) (lf 15034163414) (lf 3359067)) (node (node (lf 12013756563) (lf 128658162139236) (lf 12013756563) (lf 12013756563)) (node (lf 1482925) (lf 7674737335355692335136) (lf 1482925) (lf 1482925)) (lf 15504007331) (lf 102263909990424)) (node (node (lf 18143888187405) (lf 118756382900232) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575865442438) (lf 7453367415764194721854) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132506789224625) (lf 12080021528)) (node (node (lf 127005875298467) (lf 6125039685380314759180) (lf 127005875298467) (lf 127005875298467)) (lf 7584096337) (lf 3277079) (lf 9371954881531346681884)))) (node (node (node (node (lf 1204363) (lf 131952670539816) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 7305766414088694906892) (lf 128104447402121) (lf 128104447402121)) (lf 14698586323) (lf 3326247)) (node (node (lf 647199) (lf 126456320278586) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 720660605190799386) (lf 3959873587) (lf 3959873587)) (lf 53332690001951) (lf 3424615)) (node (node (lf 954862087519248530) (lf 127554087198752) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516129) (lf 127555160375332) (lf 516129) (lf 516129)) (lf 13208400242012120989734) (lf 1080958477897957420)) (node (node (lf 4228112407) (lf 855758703373565960) (lf 4228112407) (lf 4228112407)) (node (lf 120410416439491) (lf 1044943978355015748) (lf 120410416439491) (lf 120410416439491)) (lf 958517) (lf 1008923970718318616))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 6125012668180596998164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119311307415701) (lf 3473729)) (node (node (lf 2214731785) (lf 119860995244116) (lf 2214731785) (lf 2214731785)) (node (lf 4228309015) (lf 972881983451938842) (lf 4228309015) (lf 4228309015)) (lf 1144037465621479638) (lf 3359091)) (node (node (lf 18143619768341) (lf 972854494452875272) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235375299) (lf 972886382303821862) (lf 15235375299) (lf 15235375299)) (lf 131957033582760) (lf 12483387450)) (node (node (lf 123156108116112) (lf 6124985642184786214924) (lf 123156108116112) (lf 123156108116112)) (node (lf 112713566560397) (lf 15571026030) (lf 112713566560397) (lf 112713566560397)) (lf 17114579134) (lf 17046683672))) (node (node (node (lf 79790579942186610048679940) (lf 123157382692916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 7231979442191768993812) (lf 4228259887) (lf 4228259887)) (lf 122609976631447) (lf 3457357)) (node (node (lf 7674638256168252833928) (lf 125358956118106) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 792721502729797664) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3408255)) (node (node (lf 120407060603027) (lf 7010483398720960593928) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878448541828) (lf 972881984928333872) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856897103) (lf 837755296490422296)) (node (node (lf 88255274414891845003001860) (lf 7231799293808627335180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 7449731143) (lf 3293453) (lf 7822257242551085383708))) (node (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 765694402843934742) (lf 7583703085) (lf 7583703085)) (lf 1558297154224275530) (lf 3490139)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 972891879459389472) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 123154631229464)) (node (node (lf 1279039888305586188) (lf 972868788104249352) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5436399625) (lf 882809987951788094) (lf 5436399625) (lf 5436399625)) (lf 16174940336) (lf 12214255640)) (node (node (lf 8486322021408760414342) (lf 7231844329804901122060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 132506252353743) (lf 3277083) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p24389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc1c844318b3a10c2281c59b0a0514162cd85048d3f1b1c34f46738d8e19ca328c6c70ca11a5636386948d1f1b44367465d8da21972301c6d10c05184636286108bdf1b142f746438d92326a320c6430c8118de32186368c17190c305468d8d1e1a3233fc68f0cfd19d634786748cd71a3c33546618d1e1982329c68f0ca5182634786088d531aec35446a18d761a8232fc6bb0cbd1a5e35d86968d471b74351469b8dba1a6a31cc6390d61198e31c86628d0b1a1435746138d0a184a341c6ad0d05183e365860e8b5b1b642d646d58dae16b2367c6cf0b591b3636685ac8da71b542d646c38da616b22c8c6c30b211b063608590986b013c61a4c4f81ce01346274c8b80ae322a608c0791821304e03c8c1297bb01645ee43a380f60e8a04ac075012907ee02b81fa874b01ec1d243a980f60ea2101c057040507fe02b81fe83fb015c0fe420180ae0802122c079048908f603c823c847f01e411f424180f209025ebc07917ad090e03c824286e701641b9413d80aa04f2035c05300d5024603a8090811f01d4047409380ea024a09dc055027504e602a813882cf01dc0b3416580ee05920b5c07702d50dd602c837486ef01641bb437180b20dc25fac33717e932f60208bec9793015c5e44cbb807a032c0324c4780aa311a65cc4f9005532de06681bc826f015409b4cb58036009c1b941bf89a606fa659c4d303810de602c837898bf083c62f4cb18982130c657c4250921317e0608c5e995b0b0430e465b8c72196a655c0770be9188631082348bd301045f040a38bd2028a2fac0dd0bcf0f9c05a45db8bb6020a2f1c04b0146012c2f185e70d921b142e885f500be04b410282bb03f532a61968c9c8b8f171c0514c3584c630d2471c36911c5191632286558d961952653c07904de02d21d3c07b074d32962d884a698ab028c62a812e875701ec1d54ca380ae09c405a4ca1805a020a2f6c5ed0145327e0258143025d32762a283909937178c0514c399872079a62fc1470c39314e2bb82969893012c105803100bd31160a180bf041e097430ec04b18921a1430e81e50016000c6224c49809617642fc8c5e8b8f314c0f4400f801e028c62485c68c4b1a143124c9980aa116409c464d8c7219322edc5db014517962f280a2992f033c1484c958baa1772118c2e10461324e20d8497090132461398316991f01c41184c8d8dbe18c636886308bbf189434285de991709c40fd4c898dbe19e636886788bd717ac05146678da2199a317c1f30591173e2e7862e990f168c24e85b6990b0a7c18482e4986303346184c83906612844184c81807e01a2636c0cb18d931fe1198621814631243104c7d8396145c0f546198d8a18622eac6c50ba931ee02680a318aa04ca63cc6dd0c5d2f6606d84d7038918ae310862b050918a631482848d7f16442d68bd90d7d31de2db86db8b5a2f6436d4c7597a21a4261fc591187e1a42632c071009e072c63282330c2e31ce365862098a7314c30c4c71809e31922edc5e30d92176a637c0bb049e0a12636c075007a023a635c5e70145191e362864698d313042314c678c3a1a143254c658396079a631c32d08960daa630c1471865172601f8bec8b8b01340608219028e028c2f185e70b8a17242e885f518bf017c000812c8c571b2c3154c5d80f6316e1f180b498b331540514c5198a2028a62bc6c50be931562fa8c538d8a179a628c5e917fe04b2618c075031230c22f8c6c90be131060268031017e050c619c05f014630cc2e845ff8d5a17fa30acc410c29313e0cc812c989b1b2430a406380a6018a2fec6cb0bf9312e05185fd18931b2c2f2416980ee05a2623c0e9026d17de2fb86ad0c353116096805f188717c4620c6c90ba130fe36e86be986f01e461b4bf380f62fca2e5c5cb0c3930f613c82cc98771b7c352c6d10d4930e630e80a30b9617aa61bc277048105b603b816c986b072c0f2416d81e205b2314c0a30c5230ce36485e29863010c047406980a601a2617c6e30d7315cc2e6c5cd0d71019e0208066985b0fbc1e14c2b80ee05b2614c3ed09b1309e0e781d10b31309604383ca9847021c1a183ca984305540bc4c1b8b4e0da4226463b8b5a133460d86ce8b9f173c31d4c1f8b4a16da60ec4c90cce306e36886888c0b1814334c6c70cd118d633f868f0c6919de36e867698331134332866f8dba19ba60bc599182b009401384fc982709dc11e4c1184ea08fa209c39d0785102620480a90825303e2ce84170861303600a802706b9289e513824f16cd302e230845d01f52fa619b8be8981301ec1f483370755301e074811a980b18543648628980702a40df4c018c922ffe35685f697fb0dcc5fdc5210b312fe605680b1005514262cd850917ef16b434a86c70da52fd602c83e906e12fce1f583aa97e3034c0de442f81de10ba5f7c3cf07f12fb6069806580a601925f5c0d905292fa603d83e907452f7e03d833117bd2f9e1f28be580b20cbc1b9406780a6035c0334be389aa0f9c2604be180a6035c0324bdf87760f8c1d14bdd87ca0dc25edc5ad0cee2f6636e86cc97af073411e46938da21a4a313c5ad0c4e1aec36a4bd583ea0b325e9c38909092f4636e86da979f1084211802a979b09fc2ba4bcb853e0c041714bc9839a09d41014bc7892e106c23f4bc587e22f025e1c3f307ee22c25e0c3690705) (q (ReplayFast.packedGroup 6 0x5342674d3f808a0252694c07b00f2333258bc6950d6d2ac605c802d0bb5133624a84cc955f167414f830905c5278e03d8077091d277e55789e3075e277a557c3b107662a42550c32d001d29c66b884ca94972f442da46c18d8227a6335843093af27a44fe82e113ad29062368d3e947f34a42d649d780ea01dc4eb89fc942b09341248a14940f281c1258b1693f301ec03a8401078d27b6273850493d301e452089e902e605d452549e9948201d403c89c102e227e24f3c07500f201dc0aa807f13ce27b412489ea8e4b0e2423f4715883210ca388c07b00ee27a2379c7110e2a1bcc08686fa8e2b041c08287248e231bac38881090e2928de273822f0712152a4f3c07500f201dc4f38aaf04962ac24f4c41f0921275e4f482c3146e29c40bb89d6922f00b402f46e7947e366439f801f027602ac18987350e320a7c03d80770dce18dc1728155195e1d22373c6e715421d240aa8916954301ec03b84251b46124c3ac8495183d245e03b89170b5928fe6da873e93d301d403b8aa1147e05dc4f44db586021cd26d9c6d30b9a15c26d8c6b90da536be3698aa38d2e140a520c07500f201dc4f58aa302ee29026d6c6a90a9136ae1178aa28e6f0c0418287369b5313ac2cc4da7845e34642a44da58db616d26d1c07b00ee109425b84929b2701ec03c855293fb01d403b89ef93fa27ba553ca6302ea288a4fecd93149e05d44fe49ef93de2a9a6d0c411078d367e24c84809b3b2afc57381731445366e03d8077195d366617c873505a61caa6cbc0ad014a10426cac4191a69290e699843093df290c0bb89ee9b2705c40b989c49b2305d4501473989321ce26c7c275039a07f26c6c5630d1e1b7c6c042e3845e0b8a0e9c1d303aa16625e3cbc7092e19e434484ca9b1701c412d85ea8c8b0f5c196836b0c8a0e426c4c3db065a145c1b54d8781ce31526c2cae102e62af26c1c2ed02c936062d085b49aff036405a4d7d8aee0f942064d7b804e359c5e7811c932335ec4c88211166935ee1068219130135e6213833b0b3111a602a84689aef139c2834d7587620ebc4e34c8999121202234c05908d135ce06d80cd1399020664a80809ae31a3436a4d6f80f209dc05a4d6d8aa230226b5c0e301ce26e262ac04d18a935a60e4824d191d359e27a85989acb096c0e482490465358e05980a903fa005c0314d6188ae357e1f683769a9b0fa46a64c5983263164098429985da09dc18942938532029c1494d5d845e156c5a74d5b89ca14126acc4170865355e2658d558d1a1b926a9c4250919048e0758164823f048c00a811e9aa3156c2da46038c061a226a7c41f0881353619b837286cb140c34a86a686b70d6c00c83648aeb1b4c2e685749a9701141df833106b9352624c84ca9a8f107c2214d45883e111232ec65d0d11350e36986a90a9535062c9850e9a7f10742214d3d85420ae269dc39d092134e61a985109a6f10042704d35886634ce33586d48c6719a43194d3189da153a697c39d091534b630486d49a5713c40154d298c1605f2693c277062d34961a185029a4704542224d2189e213bc0154d1f883e122a68ec1a509b9346e1a183c29a331aa43694d1798f2180268ac5371a2713b42874d11836a05ea687c3e7080e02d2686c27705da0c6a685c04f0c96191c2e58c6b000e079a684c07307b6190a683c075019a02d2682c045012134061d383ab06620f2a66ac0db19a92616680898504da264a2f3c0db0bcd3006026844b07b230040994d0389e6153a680c26104be267a67fc425091533f6078816499f70afc0964cf981ee0a8c0b24ce781aa01046734cf7884a12a42454cf582ca05a407c848a8c5709240e4862a99e7134c2dd4cb989f632e2678c0d903790ce619d83390b3133be17c811c8c4301c413282e10c4133b619a835c99d70f941b94ce9883a1102673c22100c5339616c876c8c2b071c624861503c9314e06e8c5299c70fb41bc4ce1896216fa66fc56d0ac93376276850c99b70bec1484c6584c6072c038804f18d617ac30c862518c9336602a80b499af11ec0ae4cd589aa070a669c5bd17c53346170819b02b1333e13985f4999b13cc2aa4ccb81aa0192664c51506e5331e19a8360998b005403242e3994a0b8a661c32f06e117be2768554821f020408785ef0bb933061f68370997f0a741714cb788c20dc2654c3e50815329663c86cc99430cbc22b8370993f00a41af4c9d889604ca632c1e518ca08d264dc6410b5918ae12d862b0465062e0c5808e98fb19d436040cb8196018a632c2bb05be0c4a631c32f06bd31160a5805e866b0cd419985989883017c6218c4e987312c42dd4bfd8db616ca36ec6d50d1a13220c4c189196d178e02b85e28bb701b42ed46d9809e30e22e3c04f0b8d1b5e02c8bfc8da300fc03246cf83263102118c07104611b2e0398c9c8d9301cc65446c787c23292362c05118f90f661ec8c628d77064c64f46b183263112357c06d19411ab61318c6480bf012c02f45078b36141a0acc06f02b1079602781e4810701b4041423380e208ca0adc06f02b50576037815c810301b4040438d80e60e321b5c05106d507ae02781ea83cf013c0f341e9809e07a2099c04d026504be026812e82630134098412d809a04b21c5c07307150e3e039838e886f167421b44358b3a10d2219c59d086508d603882348723) (ReplayFast.packedGroup 6 0x3b3445b4dcf867a373a411c2f31da6208a76bc8411d9e20ea765c6d30d523b3a715c5311c55208e41182f31d96167436a866b021a3b5c03f8a3f1db3053c246841508653b5e2ce88b31dab076c74c4ecb90563b2c41c482385e6208c769cebd074a3b4605980a907c63ab42bc853705213b3e27485630a8d36be2738dae90470bcc41184e70b3a1b0c34a884d10970d2c28148238b3a0e1c42588231d9b01fc36a8661068a0eda765c34b09ce16746d74ec98b3a3b1e36186951b8d3b1634a8dc09d871a547024ec18b5a01fc305817e9d7f01fc36a8661076d3af619f8ebb8662144275cc35d0a213ade33584369d6b0cfc27e4eb388f2118a758c14f1aa53abe27585310a1d3ab61f1857e9d5710b40b1848c9d5334cc21b4ea7893a29c2752c33707d20e92751cb8d17060dec5bd4ea190c2394c4324e9f85b21f1274ec7d910b63a6e0da849914e13a66273850597ee1412389c4e70e253a5e45187fd02aa23923d7c1b5035a1eba74ac49714e13a4e2d184a118ed3a461d583e307953a3e0d78d709c8b01ec015811b1c893a3616d87b69a470d5469146a78d4e1a546e24e8b8b362182736ce6d0e5118d631a82e69d130b6c3df4e85803a3a12743c2db0f7516d62d283070b693a1605883aa9d070cfc1d54e41861a170a6a1c66b0d31152e6a185850b0e152c33e84849a871b346a186771c813a061a185109ba337441d54e7f9a5a05fa73ec4e51b5d39ee1fb8d7097b72f6c6db4e798b4215742d94e77821a04243b24db7883236da218c431089a0dec2644e75885e1662739c4290b3139c6214813508d539be16c881c9cdb0b4c3994e6b99360c92734c3690a31399e182889a9ccb0d246074e6386e214ba730c2d310fd397e35486e30b6939761ab85109cb716744294e598aba360262cc04d18b1395e0da8d709cab0d246bb4e538b36379a728c1b502f11d760dc875c8c0706d4267860302f1393e0e6827504892936526831d149d393608681b514a9379e2738d42947f16740868a3e8c43066c3104cad8b42379a50ac2111959281e50a8a06980306846004c5f84ba317a622c0d70da12e7e1f78b9e805f00bc6224e01806e3802638cc71176137560ce8dd49afb03746be4e4b84e635fa67dc19f19f508c613282308d970f6c36546c987ae1b22363c1a30d8d1b1613386c487b301441ec438b879e0e2a709c307183d1abe05c86ae8197148c709403d807a032a5ebc27517ad392629a83729c8f0e9c1d2841f1c8b0cc42224e4386be1102720c58d090938fe05380a9047e00a41d24ca187da328271ec1611c4d38ee15482c8840309c4100418b819a062a71cc2c11c6538de2cb82cc9c6b03440494e33838e08240f24dcd83963732718c4b71aa538161a58d76954f2a9c55f4d919c0a36445564e2f9472254c0a089489c5b169c2d18900973f0dfc5cf4e2b89d614a2578c9b315e22ec2714c4610599020601680808f9700fc074811c8f931f243e6834b0f95389e20f848c9c4b02f41ea85da9c47166419a8e2189ee00aa1c5c32b075e0e2a608c1cd1821387e13482bd0b8d020605c808100bd3876069806a9c37053405f805e9c3316ec18b4e1789f20e6c2a74cdb81b2336c0de4e15805e030402f4ddd80320cc46e882a11bb9384e2c9821d184e09c40fe4e11838e07940ef860f0c2d383e022808e9c1b25240a38a3c9bd301040324ddf81aa37a22eec5171bbd07762ee861103b9382e20c8430927b071c49e4d719ae2133a704c4d108f612f2703c193018a3152647cc8f0c4a362a14cc2bb053138160bb817113e92e7e5cf8381175d25962c9844492c71074222496192c225941bd89629c070b0c3584e01849e020a6ffc1c703c937f61178bca9bcf157428c40018182083c12e864318aa1744000805e98e30df45d34af186fe2ee2576c01b00220bdc17d811a935b072c36c461584c631c2105c20b0c2924f61038de68c9326b41d9893c8c8f2bb41bf8af0825f19243238bff18d600140974dfb89d6143a6fcc59308cd37de2a0853f1beb13ac2884d878caa185a555c4e50a0527ce4dd8193136d25660168c32928b25145558175140125160bb817113e5250e1ce854e926306646c3492f925e25144968173128524be497893102ea2562497c17702e224ba6f9c417183537c60da8af8928305144a0494b929605044a24def823a0be40904a39829a052c0a38a389bdb07ac2fb81328e1f016402b852c8dd31c3c3744deb80ae015415082cc98fb169c63e8c1a9bd308840354de784ba1b62656c147195937962c9859703ad378e12282f3047d37860e38ddf84d6079a6eec441024101a602080689bb72fe41b94dd989e614a26ebc3310745375623e815c9ba7066407381329ba3109c6e7c33f0b31373613181ea90a3011c1af47e7833e04ca3bac2dd05b6201a391c3590a2106160c28122811b02341e347138da61aa42a3467d8d5219f237ccd01078d1bc637886f90ec204243f346f9820a04343cb46f18eea1f5c08388508dd31ba437c810d0de11c3e391870f02121c4a391c107020a1c8a6e5c05703fa008405a4dc9883a16626e3c3491b8b139c2814dc3884a122c6a6846a9b830d1c2814dbf873a0f226dec6610d3136ee03f865f8da6197c1dc436589ce0d942a34db980562f3c2218111037936de24c847e9b6b156427485469b33))) (q (ReplayFast.packedGroup 6 0xbcc432834311ee20f4284c1db0a111aa61578e3d1d56107c30184450796010c08d463d883e0d4c17984450796010c04780cf0afa14dc31e4603855e107c24680831c7a0eec22280fd07de053c47786030ff918f6737886484f709c42bd408381060edc13d430f85b61eaa13dc2f5010609ec15783a900520cf400c80271d0a391213dc5bb05e609ec42f808305ea21a474f8e8b1d3909ee04186a905ea0bcc74f8e411cc2167c347863d061e170475682ff04f62f6c76a8837036a0c92354c2f50d511f1e27b85988d530abc04187c705e6167c1c386d30d52346421083ab016602a41fe85790afe0a4476a85351dad34662cf86c30d2a139c69284451aee34626cac0cf0afd35de1f183ab1ad3009c00c811a9a330f2c2bf88d18086033c04747c785e61f1a3e8c4a1093223423e3c59f01063a7c46f88fb11d63a6c3fc408b81160d541e54661836a29c2303c3f109910ede17a83b68a0f0aa46e443b785e6365426e83b70fa1042e20f86608107020c3e38083055e107c246814f1c7a0e1c1a98445017a03f428387d910c60bcc085885f1ca2181c3548ecf0e9b16ec4344507855e020c179859f06a602f471e83870a0e1fec36686a31d9e16ec400450786a6107c222810b0b3e03f4246814f070e141c378cd2d1ca1141e2cf80bd1a32141a2efc5370a25141e2dd86f082f313c4287410b8802137461883ca817b13ac298850c81070abc71e82f3083e3aac24681790b3e3a842838bdb070e38f420f848d10a20eb40a782df01061d3441b40838b3e1b0c36a87131ca61a5430482671a22394407e810b088a0d0c72b8d77017a076c6b485df0105141e75082af1c7a0bcc20f8eab091a05e42cf85070fc61f3c0ed86c30d2a0d1c6bb48ed83721d8a283c2af083e38f4755848d003a3a8427382f302f20e1c47688371162076c03f83470a0d23b620f848d029e23b2750c2af1c7a0bcc20f8eab091a3a340bcc14f070e3a2c4128edb02f22146200885109b905e63ec88611d16217c36186d51d4206d434a860902f205ec07e824d088a0d0c6bb4edb8fb2053c00e884d10be30ee03f86d50c123442428cedb037919862208d47066221420bec6d500fe1824330817c803b0edc1d28029003a006472243b781520f8c0de84dc82fb0edc0be834301fa1112476c59f0daa182436186951ca203f4082844506861edc15a8d768de323cc76788ec855f1bc415788c693db158c7678c3b1b010abe1578edf1dca3b8c2cf86f10da60bcc34b89ed105d3b9637888c29dc71bc44294ee19d9e30ec7684ed38692371c4f486989d931064715c41711991f1e1798ed2861f0eac1988e8500f6170418780b5080a15fc06783ca8de316ec3e386f11c552166271850c8f8f0abc76f82af05e621643e34d9587c6365242cc59d10b210647708ed51d9204243db4ee1907236f61a48a4297b71f3c76a87f890b320cc76a88de8f8f0bcc5ed82af070e1f1c20084dd0fa202cc0548ead0af2167443082910a6a36f438947d18756216468047c785e61bc41c382f50fa21f1a5edc2af17b63b7e1798e9e9da3158c2d085b29d6f10645214db783ea38ea5edc2f30de20abc1c38ed117b636dc75b4edd85661afa6dbc59d0d9a19dc6db82f50fe93ade1c3859d10663b5475b4bdb90b62f6c17a87d49da30bd44004bdb8b3a2f6a6cac401074d1bc637882af10ca04342ce8d9511c905fe03f817e8de30bcc1578e9f0de204342ce82af1d8e3b262ce8d9511bd3ade2ce88eb17b6237a758c1070ef1216600c818a8de31674763859d055e0bcc36186691d3e05bc42c84190de210ca74fcebd1da20eaa72aceb70d310abe2dd82ae93db076c4f64823851e16023e4c4e90ac639a2157c7c9055e0e1c411859f1196231c36986a91d9e3abc4624d2b8a26143c1ab8d2a90470abc42947c985e60abc4298823118d1d362cf8ed4855f1f243a682f51d62395415784010af214dc74f4e078a6e160238bc1b91ae110c634686750cd6168c21842af8f921d3417a8eb110021674755839900f60e1c3fe87170daa1b4c33586a91d9e1fec27585310a1a0d0c1ab8c0f00561fac1578e068863105c24e84309d631f24764840109ba06947588e549db703642bf4ed985520b32764ce550e9a167476c8ec9070e23bc36986a91d9e3abc4764ed991e63b260da8eb1821a16742d686d50c1619ac76c81789cab1d3443488650b3a0e1c36986a91d9e3abc4314e0788f210942318da91a99290e2ce8a428e9b1d347038e2b85ea1ff2703c74d05e6381c17a87d90f9e076c2ce86d30d2e3952703c2f50ff1038e0718e068e9b38ac74387c91c561674763874d1cc1392e20084dc8e9b3b24086859d072a01ec1c386c30b5a1b4c334860b0d520b6447d8ecf0e9a206447a8eb10a6a07d420085811c76392c26e4eb191d635647288eb111a538ae71588649d9b100426c4ecb880215e2762c28f051202d2715cec910c11dce0da81ad0ee536f6434856310c5141e1db8dbd0a0d1f262dd87c9118e0bcc76987c905e6214c411c59f105e3b5446147d784f615f23e6cec50d851f2617a88230ffa0bd4411859d1d4a0e1c3e48e2b10023b2c3fd47c985e60bd441187c9070e1f8c6f387f88f9316743e687c91b5d1f463e887d71bcf0d2c2ce86d50d86379c3308695076e0934702482385e6208c2ce8387107a) (q (ReplayFast.packedGroup 6 0x1ec2484c7188f2366c6fc802b026a0b4a634c011024202f479885370a1a13bc5de84ed08f2214465d8bc198e226ca5decd4d19d60f0a090c4791e62004433d853702f20d3c0908bc10b2613ac6588bbd1de6057c7958491072a130c09a8df8977b164c090847918d212fc5de8e88996332c4053828900ca08aa634cc6919623bee09a84671e561192658c2031e220a3c1124bbd8fa22ef2090c02b024201dc03a80a51df5278e03b807b1962278a77fc59705952f0679888dd8a6e143a33dc3570bbd004617d8f310a6e05e40088f4d16be237417a80af0cf61c440158f071de613442bc467b9e6214dc1698e891dfe19ec2758e6c8cf70bd429b8d131e722f0442d886310ca19ec4264f398b3e0b6c3c387b91e2e1eea77fc8dd05ea3cc429b817900223d345af80af08da3c1c395c70905b61caa736c1f50a5502be0578e6c91bb3cc429b801111ba05e417a824305a615ec14785131e723bfa5afc4ef06a214323d2c7a516be0c8c5734f0d9e1a144a008cf310a6e144c79880110a6e3c3246ecd151e6100467988537002600442ef8041044e08ac138828f11ba15e41ff80b491bb3cc429b85df008208ac1478047008a00546a082f511b93d361ac85de9e730d641a88f31051202b40588ef5062e3ce4058835106b202b477a8bf91e0e11dc09a82ca9e9716541654f3989e207bc0eb4f1180ca089a786c35d09de143a3bdc3050ef53bf618b82ca91bb3bfc77e88dc9dff102c2bc4efd9e2215e424583e30815237677f8efc8243011c09047d18fa23c3446e4f119e2215e236ec49d0db93aee17188d69d7312a46a94b4189da14424f6c38913d92c4e1a8842108892c462c585b694232f5c2954a0d89da34c428880471421281e5038b41141a093c5884a1980f63ce2508cebb1d7128265048b451432093458e4a09941209241278a10941328241258b129e930c141724f479dea3d027a2c0a501560a42779c15f1de53d0e13782409e8310942cc4f3f84de154279ec26f04793cee78c827305213836706814b0282254a772c0f1026d23364668ee511ad3ce6198802a9d7b3af41d44f3784ee0912119c54504653cd619e83a29e6704e41664f3185f21dd272dc59f1cb53bb67168eec9e5f09e40fe4f2d8b3a34d2795c3ed06e53c5678a884096df229c180888a96d30a842cc4b6596022e4c1908b6e931b26345b2837d16d131a6059837318d13c9e216815f1e4e3ca672884909e4f122c24683a502be2fe2715cbd31c5622fa071c07307b6038a792cef50b313c8e2ce8f169e430c1414e82e29e3f0c144484f1d859a3c6e07a85989e33029c18b4f17860a3632754c59d1d513c56482822f114d3c4e15282a700553bd61558f12815f015c0578ef488ab11542cc4f13855a00aa788c3e708153c3e2d985b90b420c1444f4001809e0002786c49d11993c2e21482ad0b313c2620d84a118353c1e5e7802b0222110a782c4631dd7165c1644897912e2f2c43d4dbb80ca088a5e0c85b0942215a56dc3f317811e9618e831f15b51e7e18087888f3b1e743d284a10f3d1e8e3d684970f452026023835d02420a8419a47759dd61dd46dd42d590120b5416b876890131dfc16e88089497292c43a4f03860e0c144384f0181da03bc2cc4eff8152071277ecc2b031d3bee0e2818e9df30c1472c4ef787e615d2778c3f11de13bd602a8317059d3bce216848c9de30d145d04a9188560e921c9c3c71a020e4c5f94a8d8256209a4a7ca91129e0dfc5464eef826e119a776c5a111a93bae3ba87769d133a244344ee9865e0dd2773c4e70a8d3b961c488aa9cd315647344b2585b6214a513ca271649382e70586cc9dc7168c2d288789913168c250841b191216ca770c0a909891b6e18386db1cb12f4e20c841b117915262ac854887f7100c1fd80b48cfb19f45e94edf85b61eca76dc5991c4313d47104843869a1112240c58f09010b4e16988429d870c3c42d4d67884e359a74cc5bb0af6333c2bc4e05897616ea2a4c59b0d1e1b3474c86b50d4615cc12485488d4f1a9c2a44c8f84b6323a6a1c59b1d85292e16b87988d67350c702469994961aca329c6530d31355e6ab85b68f3b126424e879c9daf0b6c3d64e5f9cbe152627385489dab0fdc38b4dad8da6139c6d64ecf8cfa151a761cec30d853ab633786cc9d430ce41bc463f8b363a622e6c5cd0c7d2ec61b48bb0985b0e1c6164e9f87d60e9a74ec4270b313a6e1f183a69a370e1c68d4db184fe36c2705c677090130761a283f1183a382a748c34514853a162ad85b49b6b0e246da4e6f84fe15ca730c69b0d6539461f583a49c8b12542dd4e41802e00a41ae4d9f8832367a71ec4f10a2136ee16c87689b430f9c1ca83c29aef09fc2ba4d2580ea01ec05280ad1b41346620283c6987713a42ac854890871ddc16b884297b711dc22048af815212f2169c2d305b61dfa428ce91079120d6366867717a51fce19883a48d5307d427585330a5519ee1c48ee08c7b13c42758dda8c070fc46dd43b786620ea2157c44d0ce619ea041c043011d007600e83b7010621942dd8083003a0bd4482859f11ca1ff474d88ee82fb06d4265401d855e05f420f8eab1c7a214400e417d8106219417982af010638f420f848d029e180c2cf838702fa22dc3fe8c3b107905f645787f302fa20d2301c60301060abc71e863d0d52) (ReplayFast.packedGroup 6 0x17c36785d104ca17c44e28131058a11247504fe981aa24b406e8fe786fe27327f2c02901520dca22ec3cf07a20f4c4e589c913a211747b54fe38326098c50a4fe1826e26da7e3c44908963f1a7efcfc913753f7624884c49fb7150c1224e39889209ac7ed8e3913793f6e30d8bff058204c27ecc5251ac60dca7ebc05301aa02d2627c2bb058e313c4db4fd586fe273426889ce9fa701c41328c6a9987330c7e8c381138d3f3e4e48fcd87be27527d6c37b1f5a271a7e5c26113a93ebe7e189bb06f63eba7e4cfc31ae53f1e09d89b69f8b14944e94fb39f5626ea6efcfc31399192e10f89d280d7081c03589c288e30b7c18d420784423872035c0d31bd2271c23889bd040e26fc10f806a840f081c7d085170c96172c6f04471889211c47e289b688e3112c23889d11bbe0f9c4e18fb313993f160698139002a2f8403189cd1f6608844e144718892112c4e789d1197a134c25e8d4508e13f0e1bf837b125a32f44e34fb39f663f061bf892c850b09241038284989f051462749ad80e226b27dfc07100e627044e583e31add3ef610389bc8fe70eec3f94fbb840e09243564fb98776271a7dbc489181124f649e89bc98bf317c4db4fb5863a271210ac21513793ece1bd89c7197a3e9a7d8c13d08b2273a7d7c9c713a63eb66738fab8646270a7d4c20913793e9e19189ba9f4b0dc47d1c45b139d3e8628b832907be0daa7cfc2e905f6304a033c0671bed3ac605a85bb07ce15fa73bc28f0b02035c1154c89991226941bf8ba099130dec1be89ae96df1e4416d884c95030a7c17148a1842a2caa442c8a106022212440c88106022272436c307060a21b2437c307060a21ba3cfc4530b31117622e8c268f031e7c3bdc77b0f0127764b3814714f127667818b6e8f371e6c126824913b91e6e4ec824b15011d9e3b3879a961b3bd41654a39828604c24c0c53d0af11f6e25985ba8f872c3410b89808ecf39dc75887da8eb71d6c0dc81ad0f851d6e3b381b50eb5278e26089e30169224e07b816490ef21dc1808892929705546444941947225044a549a786fe0dec4d34ecf86c20cc41e34def836a30826c8c29f06020b8a507c0a5038527ae20c810708651cf6117807b00ea01e403b807f141e27ac1c481550e79291e6c88a46954b0d4c0904aa182720b2a3a2c7090e961c443a280a5003e004c0e281b91bde01d403b818f14aa041c38c49fb87123b3c23f49e3815a278a4a2cead08991c4e2cd8712926f1654294422983ea08a21dcc07f077124d663c8bca82a727ec0ba8aa482a30f5c550400f82a2054c00741dd928a0772499c9351f3e24cc12489369f3f092c1268970940f01d403c8a069f3b02ac18949e793ce1d227cdc07b00f215527ccc41d08da119a49ac93512de093c4c14f979a9a33ac1e34f9583ea0a3429a822492cb0d4c4b28d389f27009c2158f9182ca12421cac3950956122a2f7c07900f617ba682c4b70b7532562978bf50a9d30fe64a86ae877b0ef406883e308191ed661f850287830f0468247a38fd204243ec479d8f3a1e8c3da45a58b4a0c246d24f8f88ae2fd27c6cf0100553e2e1668f1d1b9204e26d7c59b1b5d3e260918490847f074c11f4f87802e327a634c04301292cde1a984408a6314c463485788c43012c310495184ce098c12d8b368c4301340288950836f0b841ed85450c4206dc3c24f85948211b47c1c04708813066607841718311c9620d87249f0313cc2a84f7f81d603bc2464f7d88020f0a700c3e506ed2cd6700820904262cd2700cb1f041a2c3206dc4d901b6136a554c59d0d1d27c64f8817502e227fa4f8c9f102ee2aa20eec1dd1391291e4e78a4902e629520eeca5302e6291a01bc037049e07747004f7980623de24a9c145029a254a788c20f1e213dee0e98c129ef3085402f47f387c61fca7bbc1651ee700547b94f75853e0b924a0c149034a28e44a04f73804e0d7a7b8c0d700d53dbe13882969edb03c409c4f6b87d20cdc1bc47f78012003436c47658eca1fdc0d687b48ecb06e40da87649ed30cc47284f5989d63d627b3c3e10ad53d96256848c9ec703a409d433f8b261234248833f1ca13d861f583a2962f0fcc1a38571162e140a159c41705653d7e279852a9ebb0f2c208839707911b8e0f182c88d431a843714f5b89da3d66299850e9a230a7c68883010c023d5e63c82e499ff12dc67f4dad8b3636b262dc07701b6316a38dc07900ea095c38d4f558a4a2f927a9c07904ea02d20eac241047a07542a74c9d83423272048c0d107c60ef4048801907453d4627685508ccf199c3274f4f853a0b9279cc37d17453cc62ca82cc98bf0b0462f4e0181763802745c59f1d15377607481389af700a46bd433d867a3772628c04d18a104be026812e98cf145c6c48c6703d13c4630d85d700be000c0f3493180de24c2779c59b0d1d37e625884dc9b43011c606811c98e306b43024c698b7616f42988ccf0af5307e023835c90b30ebc57f46bf84fe0c92302c419020e10cc3028c2085671b0c334843314860acc1a188590d7d02f624c8c1e815f15445eb852e80230be4798853700223b2c79880110cf614dc0bc82f5017a0d4c5af850d0b2611140888121015e00aa090c07500f60f2205ec2f5015e3cc4008867b0a6e05e409080bd0a1a164c2778bbd18d231c46fc802b1de636842614df980ee)))) (q (q (ReplayFast.packedGroup 6 0x6744d6418f871603c407a80c7139a0f9c1f18493031e24b405f89bb03572f644e7418f9372031c4e683e313960f9c4e8847d07ca275403589bb031e03144e181ab00ce14b20d5c06b137626fc06389cd07ca272428b87ed03561e9a0d9c0f1137206cc0ce819113a226ec1f683e71bbe27220d9c01503660fa41f189c9139a02a410341b381e226e40378099079a0e2c4df804f014617fc05480e1002a00944e581b3048a0b7c6ea89d107da0f9c4e489cd040f0dfc032892c8367272c4ea83cd00de026402785ed0cb617ac34285431a6206cc23e89d107da0f9c4e489cd0a2e0cb42b283f3071906ce1e68027002a0e441c7832b075a0d7c4e3415b891a0eaa04dc0f11372066c1c589bf0132038400d801f004a275410380b7018e02d44e683e507ce0f8c4e489d11396145c2d8847d01361aac32c8f670d92150c6f189c08137031c4e683e713a20f8c4e5847d013617fc341815b094a05bc26381b3180626ea103c9d505de0e2c4df804f01e226e403780990336149c2f585cb057a081a293c0f301e20f841ef83db13a227244e58c0b1ed50bbe28a89d501e226e40cd82ff071626fc027806f01ea03cc04c80e1004e00942cc84f309d6378c4e082ef03960b842938231046a15144e58623014626b42ff815d08f626f45f981d913a2170c2d8889c8c4703cc078802707c20f541ef89d1139a27246058bdc8a4f01bc04c80e10c4631cc2ff85e502ba0f7c1ed847b139230244e5438b87160b1c4e2852703ea0c7418f89c319b626ea293c52713920e2c16389c5026a03c44dc80f50036007c48480b7018e02d44e683e307ce272c24989d513a2170c23e85b111c6233a804cfc31375242607889b907160b1c4e28527139200940fe89d500a2066c03780990036007c1ef80a30bfe1a0c7e089cd121202d46b980dd1f6524264e683df0336038448483e307ce272c4e8847d0b62056c72b84a49f83192c7e0452781e226e41c582c7138a03cc07a8599026a009c2938f6b06f227544e583ed13a2124c2e1847d0b6223a27edc5270b31387616f8fda98830d9c03590091f650e2e07a80f3004a080c2cc82e98a46274a04cc09913a909b67f78c4081330ba480a8259004a09844e180991a06032e7d381fc813309844e180cb05d2405412c80250132080c0fd821d1bb1026617482671382153413089c304da271406589c9202a026412c802505760ab41638599136e10b407c89b91c3a14a4807892d00ce0e2c4e6500f86fa271c5ef8fe69c3b07f4102821b137a24b401881471881032e4ea801f04b2006c06589cb07d202d480a802504ce09844e089c31c3a07ec145900f0479387606589cb07d20ba413389c10a9a009c1568e1c81970ba480a838713aa09844e1854f0196274a80ec26d13a90ba680a89d504ce2704727826d05d1406e4e690199f5e272280bc2f318220bba80ad013137d0ba617489c4a02709ac4ea5011a022073c0e8879f139d404601483749fd309ac22585171fd133ee4dd819319f604b44e282bb0626403e17882d2a01b0c7c06c89baa0170e044e3833506fe27244e989cf019614943cf837480cf08842bb8066a013088410d852c8467099c1194fad80d63eb44dd500787ce035c4e784d10822274c2bb8ffe9f8b3f144df50058b96373271cc06b137626dc0c98e38818f030c0639000a00727347d7c37f1f5e24b266bc24507560b7c66b40c1818a0304800c9bb00d624b27ffc06b1f653ff61bb89c89ff714940fe4ff9828e24b27fbcd6312593fd60a689ba9fe70f7c1f083db139227447c789ca9fe317442f88cfa9fdf00c44de4fa7843a274a7d2c2bf138931660978c5900e200244e0836b0a2a363a70ece7306e135d6031892c9acb099c4ea4d63842e26f266cc0d919b133161bf89c897df2f947e844a393a608744e1449b80d63e9a1c5cce706f6271a134c2bf038e082413481e504c7186c30c8bff18d6001409640c9857e26da035c9d300d6034c06489bf043e3f6400c8062819303244e282631c39081e71989bc81930324103426384420c744e14207840e01ae4e4806b13a9081e02980d31ade27044de8e1d0442270c13181c7040a078c66281e50c2e31cc6b285430c361a0c4ea854513962fd47f28cbd17ea3024212847b0892353428a8fa312c626dc7f489b91f6e274423281a108f2131c25140c9819226fc10f85251ac503261f483e507da0f344ea80c9040e270a064c26b137a071c0f1804f139601cc4e889cd041a03242b78cbd138e35d466281e50c2e187c30c86550cc631ac1c5849b17dd331615d80d3137e0b044db8cc5026d37b619089ba8ad327542b783d50192145412c80b308923e944db804d033e30144df82751382362c34285690b623f8a602c19f009a0b0c0038c6b18f6186400581ea800f00140038dec850b15bc064825904f209dc4df89c11f7a26f430a8c0505093e961b68fa49fdb01c449e4feb84b209c413989bf138a072c1618fe983d617dc6e94fe593aa0f7c1f089c91fc7274478dc457139d28e60c98195058b26dc16389c484cb03cc78d413181aa24b401880d9137603744e680b7014e064c0a18fe3137e04c41e783d108ba272c4e481fd04063dac10282bb0892017c6218a38826302dc06a892d01b226ec7f189bf0286064c01880710152029c7f489c91fca07f410182050576) (q (ReplayFast.packedGroup 6 0x7c05b80c7016a27341f383e313a230044e540a3804a056405180c1138609c406540a382de00344db80a304ea09e413889c1138a270c15f832a814701bc00689b703320264026814f02b205bc0518bff013627240708025040607f415d82ad1f8231ec64e80fb139a11244e8842d139e0f9c26884bc82df026c7e74159829e026c4e4802502b209e40b781b313860c840fd82bb1f9a00344db819900de02640708c510b8a051480043218366270c0a7815904f205bc00689b7033201bc04d89c9009a02644ea8c4107be24b432189bd0ba2051c7bc41b3804a06cc7d38c8a836701bc00689b7033202640a7815904f205bc026809b139206cc4e683d101462ffc07082bb189e32744dd89d1139e036426981c48367053c0ac8279013600340d9821d18a505be28a809b139200344db80e10036007c01280b7018e030405a89cd138606cc1f383e3043a322c4e889cb057630020acc00d004a274c0ac80c102dd05664e9800d004a05640b7c9c3043a322c15682ca82b300344db8515138a2754064804d013627241ef8199013201bc2f58685065627040ac82df1c9e150c182856a82b3026c4e4800d136e01bc0cc80e1013231ec4e7844b13a201342f285fd064205644dd816f19650cae04d89c9001a26dc037819901c2026463d89cf0896274402685e50bfa33440b78321196626ea0d9c9370a52164c07d409b8366026c7e2431b801a0b044db409b801a26dc160809a857b27146b789c0840f00344db801b003e081a0d9c02703660dca103cccf01ba271465182c3137d06ce04d82bb001a26dc01280b3040606ae16089be8137026c1f689d1001a26dc1e681a107ca273406380e101320fa44e5807318a202a400a80651ff1026e00a81ab139a026c5f0892c8137026c4e1802706e210a42248373001a26dc07081b308ae27440d0813317fe051c0608515001a26dc04c8f11137e3f6c07b89d513720f8449841b3804e0dc4214800d1e36119204dc02706e23f9404d41ab804e0dc47f180c7004e0dcc28a83710852112400689b7013203840d083d318f601bc00389b9137e03dc7ed418f9eaa274a04dc00d136e0384013809b04e209cc13789bf138a27041b88373089214543f380f18bee373204dc00d136e026407080270036007c05a8fd7016e036449689bb0286064c628806f137203dc07c809a81930034064404f87da0fa44e8847d139500364ea800d009e270c139826f04e227144e089bf01e2185c0c78515057a37320c7c0f10c2e003402789c304e226fc13989c504de27040c789c9057a1b120c7c00d016632d2078c0f11372003402789c304e6271413789c105c209c44df81cb031e02cc04c80e1004e31cc2fe823502ba150c2a2847b0756272a027c00d009e26fc13c8fb4809f00340538015009e08141078d74809f063c00680b301e226e40378099004e013c4e883e101e6272466480c1135a270413b8e1f138903ce06085171279026e36b89d2809f009c02783d507be27340d989c8809f013c060818f001a03c44dc806f01ea03cc04c80270bd6172c04d89c5031e03c44dc806f001a02cc0138cb71392145c70f409b816609dc4e081cb0bba026c4e4418f801a02cc07889b901ea03cc013819d032227444dd806b125a026c4e4837f0356273204dc46113a62fec1bc400d81e226e4013818f001a272404d819d196e274204dc01f0036063c05a809b137635cc4ea8cd913860f5405b838b137e03c44dc806f063624f204dc9d50c46026a0d9c46117b9026e07889b903220c6c10389cb13aa06cc00f801b031e02d405b838b137e013c037809901c2009c01280a30bd617fc342809b135a15ac4e0854319ad0c6e00689c9031e009c664409b81e226e40c8818f001a272401385af19920e2c4df804f01e226e40378099003e006c0c780b5016e028c2ff8207139606cc04d89c501ea03cc07080270b8e26b415d89c106360b7c0ae847b07560bbe2a68598801b081c4e589d50366007c00d818f016a02dc04d89c5071626fc02780f1137201bc07a809901c2009c28b83df1f9226ec0c880a30bd60bbc2e38d0b0db217fc34289d102b60aec006854306d615ac25085af08e20572103c9d50366007c00d818f016a02dc1c589bf009e03c44dc806f0132038401283db040e16bc19589c90a2e3f244dd8191014617ac17789ad0bfe1a144e889c11baa38742b5432b831e009c1b882070b5e27541ed801f0036063c05a80b7071626fc02780f1137201bc07980990892302c4e8819d08fa028c34184a6840f27541ed801f0036063c05a80b7013627141c589bf009e03c44dc806f01e60264070832b1392081c09a8c0b0636274416f819d18963752103c32b139227541ed83870366007c00d818f016a02dc04d89c5071626fc07889b901ea0264070802706f214541038fdd13a10cae4ea838b137e145c0d9801f0036063c05a80b7013627141c589bf01e226e404c80e107ae081c4e882ef03223f7a177c06f0b8e0aec7d84207809e01bc0ce85c701460aec2ff831b05be37520d9c01f031e0e2c4df8fbd13863f5c0d9418f871626fc7d4818e83670844496418f871626fc0c781b313820f3404d89c501e226e410389c907da0fa44e889cb13aa06742a28c64840f400c0c781b313820f341c589bf01e226e404c83e507ce27244ea89d10a2e) (ReplayFast.packedGroup 6 0x3edc23d86c713a102c603380b1125903ce10e82710a4a372a04bc9d3203615dc04b89bf043a3dba04bc9d3203615dc04b89c900ce24b407989cb037e0df44e341bf87761032079d01b13a615dc04b8067125a03cc05f89bb0822056626b89ce81e701cc80d89d504d627241ef89d30aee025c0978067125a001c7d48411139e3f5426b89d11376065c2e380f305763f1a058c2110c29025e4e4812f012e02cc4e98067125a314c7f34097816602c405689d300ce24b4102821d137a26fc4ea8de10c3e19341bf89cd0bea0f8c4e889cb07b2362404b89b6825f04bc4df8159139205be28b89d482b3274c28a8159139a35f45f38d4d07910566033892d025e26fc28a80c702b20fb44e889d504d60e044e3832f06ea273c22d816f136d0566033892d0a2a2fba035c06b136d04c630985d8825f274c10e8271025e314c4e6412f8a2a406413880f88193309c0fe406780ce274a035c45b0271019e03589bb00ce08847d540679ffe01ac4dd8067139a031c09889b70326013406a89d507aa018c0a289bd003203244e48fd9137e0b0413582631c6503260338fad1399019e03389d5026226dc03589bb01ae051480389d107c226f40c9804d00a603047e5812f0192087c4df82c11c6609a430c89c51f7e31aa064c9d5026226dc03589bb01ae0514031801917ba3f64064412f9f9603044ea8131136e01ac4dd8145200e27441f0819313922f842258017008204bc4e38fa1065226fc1b5821f0a2a316415d81fe826301ac4dd813102663e8c24d89c319ce271c1bd89c88267001c09c4131939a0c8c033c067138503ee0d081a3058903e64e9821d20223fea078cd61139d032e06c89bb029a032c7d38200819726f401880d9137603744e6804b016e029c51c821713a6017c10e85d503fa363c22e89c11fa604c416240c99c7226fa051c2c10d61026e6b98fb28133317c4964097800e006e2248138801b3e7c6c14009985626e2003c09b13923f344ea800713a2025c05189b90136272400a801b01e2270c65589cd001208141bf892d01aa018a004c097000e274400d80a3137203c44e18cab139a026c4e480c9137e145c00480cb001a26dc04c80f303264022078c09b139203244df8517000e274404b8009019600344db80990036007c7de80f3032603ec4dd4097819603244df809b139200344db809901e2025c4ea8517180a27141398277138627047de82850c2a273430f864d1b123e844e58bdf138d025e05980cb019226fc00389d10136272400689b701c2025c06380c1139a270c103826f026627544e085f90a2e4012078c9d501e2028c4dc800713a212244e5847b019603244df809b139200344db80990a2e301432289c50a8a09dc4e040f18166032c00389d1001a26dc0708097018e03044e689c3040e09bc09989d5138217cc32a80f0819703244df800713a2026c4e48449139e032c06380c1001227344e180b309a2081c13784bd13aa270428b8dcd1b0e03c2065c09b139200344db89cf0892001c4e880a31372006c00f80cb032626ec07c80fb8bce377a07cc4d3014e02cc25e815f0385032e00689b7019226fc16089d5019226fc04d89c9001a26dc02680990a2e032c635861902b1032e04d89c9019226fc28b800713a2028c4dc802700e201cc3a889c113960fac24483ab0a9a14ba064c0c904e2270c13c89c5019637b2078c0a31372026c4e4847b09121b244e540cb80d624b40648279014e001c4e880a31372026c4e489cf037e0dfc0af8cd313990326064892d014626e407c8027002a006c00f80250c9607ec0fe82e91e490326064809b1989032600389d10012028c4dc800d136e0264070801b003e00944e685e707ce26ec05a819301ae24b40a180c90892273c26884bd0912272c0398fef0bc5032600389d1014626e404d89c9001a26dc04c80e118aa01cc1be89cb138e12245ef40098036007c05b80c7016a0f9c4e64007804a001c4df800904f2032415d81fb0196030425140cb814626e424a800901920aec0128007137e09e410180cb138201c428a81fb001a26dc0d0809b1392112c026809901c2006c62a85ed1f8219344e683d91396051462d89ba819716ec68640c9800e26fc0048279001a26dc0d0809b1392112c05189b901f203dc04c80e1019231ec03880731382272c17682ef1c9d032601280c101f6032c4e14009800e26fc01289c50192002406089c304e203ec065c515019500264e2809b1392038400689b7019232742fd864d18ae001c4df81a10896028c4dc80f7009a02640128c7b1fa600244e0836b04ea14541658202800f0c6c0e389c3013627244ea851701e200344db81a10896026407080fb000e31ea078c09b139200344db80e104de09cc4e089c5058603c464e41c793aa030400689b70342026c4e4844b013206ce28b8fbd01e505be0d08a1481e7342c3fb836a8147275405189bf001a26dc0cc806f013627241ef816f01e6270a0b7c1b30166026c4e480a3137e145c00689b7033203841378273138227140e58feb05c20b0c7f484490d8a05bc4e889cf0c2e031c2fe89cd1c1205720d9c09b1392028c4df8517001a26dc0d982c101f506ce00689b7014626fc160816f813627241ef800d136e066404c806f009a17ac2e580a3137e145c0acc1eb038e26f207dc09b139200344db80e10036))) (q (q (ReplayFast.packedGroup 6 0x6c4db8067125a051c0018005000226fc0058009016e019c496804b1fde30ca005c00700e201bc4e089b9039a0032000c067125a006c4db81471f52001401980010007002400d89b7032626ec6b981a113a2019c4968381138e3f0c4e48ca1139d000600589c31f52006c4db8009016e02a4033892d009631ac61980010c32000c22481e706d214547fe4033803626dc00480b700ce24b4038806f013a27044dc82990c39002e00d89b7001202dc033892d01b226ec0c98a14800b006c4db8009016e019c49689c50066270c06c89bb028600144df82c301e1001600d89b700ce24b40048033138603644dd81430016271405b89bd0062013c367805f000a3fc2027c067125a002406e89cd040a322c0e7900a8067019c496821500ce24b47f7801b136e27140cf8067125a012c00480b718c226f44e28067125a006c4db814700ce24b4002801b136e067c00480b7057e025a005c01b136e27140cf8009016e019c49682bb006626fc005800500b2271c4de804f139a35cc06e89bb1386050c04b404f801226f403383ef00d6037c00480a91f92013a04bc12d18863de2035c01b136e0024033892d01b2032c4dd81f50286085c37640598012019c4968059138603741c089cc80b3002404c8d731bd9002e00d89b7033e019c49682bb001617144e1404f831e2722019c01b03c60b3a00dc009003603744e6813300ce24b44e7845b1989006e099803300ce24b4004837f0135002e8068009800e006c4e4800b00120fb44e881a1136e013c09c4009809e00244e6801b1392019c661892c809f002c00d89c9009e26dc0d08fe2809f006c019cfa31391002e00489cd00ce24b47e88033138201e400489cd013e006c4e48059012e01ac4df825d00ce24b4060804b065e002c635807313960fa46b780b5138a013c2b48bf4809f006c4e4807313960fa45f2400b8066270403c8009139a006c4e48059012e002c1b98d6f016a0dc42b489c48017186404f801b1392025c03589bf01820fa44e5807300160dd428a893c8017019c496804b012e030404f806b137e097400d89c907d2272c03985e50bfa083c0598033138202c44e280c70b5e0c6469382bb05be0bb40f289b90016013c0ae40c7812e01ac4df825d0182019c496804b013e006c4e483e9139601cc2f68639041e00244e689d50ade18a412380b3006627042b389cf0a86114c11f40338012273404f801b1392025c03589bf04ba019c496820f0182012c0e589ad1b16145431286850702271c1978d4d06e6272c4ea80b30a8a15bc11a8567060a31944e24009803627241f2805900ce24b404b806b137e083c06080fb01f235bc4e080090a2a2f9c4e3803301e6195c2ea861900be031c61a40f3803627241f280090a2a0dcc1938e0101e6272c4ea805901f603e46b789c10a8a027c00386cb071a11ec1d68ca9024e27440cb819d137626e40c18166824f118426a89f2801303cc4e589d5003627241f2805901f603e46b789c10a8a01ac4df81cb013e025c12e8067125a083c00386150c2e187c63986550c7208d42b282df0ada10341d6838f08f6055c00440fb81e6272c039801b13920f9404f8059012e01ac4df825d00ce24b410780c1024e26b407d82bc824f025c03589bf04ba030407989cb00e6019c496804b013e006c4e4820f0a2a2f9c70089c7139e00cc22d8c33136e050c5ec89ba81f7027c04b806b137e0974033892d041e030400385c705760b0c7f040f9938a0f940cf81a3032a26dc4e889bb08c213542de84c281e7006c4e48d4d0a2a03cc4e2801b13922fd404f8097018201ac4df825d089230147d189b681e7006c4e4833707ca027c02c809700d626fc0608d6f13822f746a685151fda273c22d8f8f136e06844e8409f939e3fcc4ea409980ce0e04496401b800e026404f801a8133001c04c82bb1fc2026403581aa818f0aec00381271fc1026604c8faf139a019c496809700d626fc12e820f02de27541be89c703d2187c31c80f3018e319c4e583e30fe606fc2a18cde818f001c2248129018d03ce03589bf00ce24b404b825d018203c610589bc8133001c00dc099003603cc1eb83dd139603c44e840f3812e01ac4df825d018206cc4ea40f19f5e27341f38067125a0df47ea8fb90815026604b806b137e019c04c40c7827226da035c06b04f22714058c31d012d01ae02b809700ce24b403589cd18ba272c06389c9043202c2063c06b139a015c1f280b50046274c2928cea816301ac4e68057012e02c44e883e71ea627044ea8545018e0f9c033892d1faa1042063c9c1018215b431589bc816301ac4e68097000e273c4ea80b101f606847f040b184c20304033892d009634242e889bd1ef22f647fa406b93a6406404b8067125a001c29280f113a20f4c4ea901104c2080c15d80fb139e35344e580730b8a01aa04bc9c313a6025c05889bf04e2149407c40b180ce24b410889bd016227344e18097025e031c2e88c4d1bc22752063c067125a031c0038c49028e01ac4e740b19386025c02c812f13a6019c496857707ca275465384111382099c07989bf039602c410281e7137a313401885d11c3605644dd40b193a6025c1f280f3137e016465389c1039615dc4ea812f052e0a4c1398247138a02c430b861b18e61a0c1198231139626e45fa84491a9a27542908f811ada) (ReplayFast.packedGroup 6 0x29245318a3d14de295c5358a5b009a07240db413f81c605c45738afb15ae2c14170854505b21e12071caad14e62b1455c8ac9027e038a02bc11f00a6015c37481ca85b3041408388448363126c17d80db0606128c24d817d08920bec17b82f3096205a424184e1098612940d687ad02aa06c4674811f08d229220d8c1b10bd20cac4ad8a4713ea00b4023811b01c203a453986bb17fe175c16c805e894b130c24d848305e605f417d816909620c0c25184a51559130e17984b109860c0a264c3db1609120e0be82f309620bec18184a3093606f406c848309870b6c3c444a7879e176a241c4b103560c5c0b48483157e12960aa8ed689073b5c0aa831d15710c0e251849b02fa112417d82f705e6112c24a84b1095e05a442e87310ef22124397872d035a18140aa8855155a0dac52081ab09aa06f408d80fd180e35fc18b8ac7016e03841078c2114e62ae455f860104be0c0c33b8c7b079e120a225c49b0895119620e846489370bec17b845909360bdc236817d05f60bcc25282db08fe1e643d587870e2a0a740aa866518f23d2224dc46d02fa0bdc17984a3094a129c08684c3096216fc17f82db0f56126c3c344c38f7e229c63888e8894f0b6c3cc44a590a6211c42d8c710eed128e17d82f708b1126e38a829d02aa3d5c332444b85f6036e06d81bd09b505f617d82f302fa3ae467e84a9084a0bdc22582d288ff11fc3d18107020a214a23fc7990ec604343bb4469820a1d9a0bec17d1a0a0bdc744417d88d205f215fc84705b61e1a0bec425091a125417982fb05ee11fc182817d0b06167c2db885f057e1f620bec17d09273b7c42f417d8d1e1a24538817d11d911a617d8469092a341417b8493100223cc22e886889270bcc17d8469092a053c17b847f060a12242c185890b6e32347a44489860a1b3463b8c790b163d22240c2ff059511fe44c87e1108e11760da845c88fb2c447a44469884a11a417d82f319fa112e6e1846b1126112a23dcca5190911c61808f7488d30bdc169446395521a242ce834507e23aa426781770cbd11762cf8a7088b31f6416d876288af32ec0348f710795114e2888b41067d113615f8e12821311343ef81090ebd113608681050f050f8621284b707c238c2225cfdb0599104610e8e4f04ad0fb67b98f9087d310946a983e199fa11921efcbc91ea10f761ea8dc287b3059475c43d588b233f46a943d390da22021e6c7b705b621821e0c5951c9e14aa07bc0f702d50efe20d84a108990e6677185ab11150e4624b8944855f106c1578724871f1f44474438d87323e4a18cc02506310bbe17785bc87170b1c0ca43798b5e3bb21b5c41d1f090cae06883c08653008c6bd4327981a2022190c59d0d810c6e1568f1c8633005479342ef8e1e3a62176c4ef0c790ba615587c685cb011419883bf06bd0266644809917390b7e2ca8158822304540888e20858b1324616847e8587194c5e242c186ce078c78241878922061c1e342bf9aaa05f215ec4b90b750a662ae8232852f07dc0eb4285820e299a13ac4e30a0509be0aa8e0a84db0c7435c40c18b3a0302134c59b09ca1f32133c0450315098e2108d691085097618885bc813302645d6425184a223fc2b1890284a3156c2ae88fc849724044838559120901b6036804b01722562124c07f0c4e094211fc4f309ee091211dc39d1f1210b408e8047008636fa11ac4e51cf21a8465642338d3215c2038c07118fd01f603e879b13b508c620f8711148211b42548eb919ee3e14075846908ca311c67e84630552388c6a640c985960b3413c80c8842b09e4101420f82aa06b41808c211a2e3dd2105c3890cfa151a0fdc55d03f5081e2b784cd0b85080625b84251a5d07fe1828c8683f730bc2dc41eb828624fa0f4c4590279079e6b484fd182a005c08d41e589ca169c2c841cf8dbe18c433c848105c9032e1f580ca8397298c52e8a3d129229547018a58838f268c1d889a08387277c547407d80fa1e6c53f824f150506fe19c83708367005c012811c8357029c0de41a3808a331a0d0cc751b89065613c831283272b2c4fb824d15a505461f183a280e701cc0a8418f845e30ea0c1c597057105be0918cae82cf34b4610415d940a0ecc57a415986720dd20abcf03111504ce1808bcb0b9e0c92097c7d111e504b63e18211041225e2094c0291c2e090a093c39d0aa503ee144857a81f30d5422240f385e20c5a078c2f11e31032e19883aa818f09fc35f85cd0ae503060838d34816302c43f28105109d02c608381090fa5027e41f883707ea20aa001c0031436282c1248a12813b027453d814712d102760a6814512a9026e1b4851e813332241c089a8812f13cc276853880d7242c73f406792a6277202cc41d166d013e2ac8570806711dc221401b805613ec11d839d0aa900360d6827f15b22b7c2a28ad480170f0c1e4800981a2023a003c595059100163bd83070f01000e0018b47049a2c7a001c24f04962c52000c01b136e00cc7d2800b137e001400d89b700ce24b400189bb0286000400480b7014e001c4de80311aca017c4e085d1039a17c40068d6b19f500ce00080331aca2702019c033138a002c4df8005003626dc033892d000626ec0a18009016e001c0e6800d04da26e2019d01d0001002e8098000800b019c7fb4003801203644e18fcb0003027c033892d1ac6)) (q (ReplayFast.packedGroup 6 0xe74093827703a9136e71a8d9501250f761ee83e089b308bc72944cd9ae20c8c2ba44c981fa34f2263cf450af513162ca8393854a16f46098550848b091413bc2770b79062e2008ecd09c20e4c066818b027e00645f940af89e602ba261c4951a39129e0aa89eb0c663dd2162c6cd0daa3adc33b868d06860b12252cbf5015d128e68d8ee6856b09dc0ea82b51ef5120e2a984830aa1126e1c48364861f37645f48d02856b0ad42dd4239869a006e1aa801a82c70f6c697839d1efa104c18782390aa5006e1ed835f1a76058c00d44898b32121e1ed8cb8890713e47b0447d895a136a23dc34d088109961328138838f071c49c447189d239a2234c957029a29f2233c147028a25aa232c4171e59118620c80c088970df457b44498b2e11121fcc53b13210f962728aa287b70f946f583da87cb1ccc16b870687b71ca416d870687a308344b843cf865a26c479c8bae870706445cd432d973e269c4d5430f87fa10144f1430386d22ed2175c16305f90b865cd8b890a8a2d3216cc30d0b790b1e6fd836082a7054c4f742b5890e0fac79a428d95ba286c0b98aba82bb057457e427984fa0a0441f42738b361674461425f979e1112072c42d085600aa05dc8890602229201ac0bb006a03920e1c9df038627841da8a9684b716f42624253903e09fc4024251842e386a125c43d085d08fe274855913f5082e203857e83d71ef416d8866839711dc08541b783de088a0d8cbc90aa106a60a38141128d069e51d814b1299054e18f82ff063a054c526419f97ae30dc164419b85d6224a00ec01d1a3d014e029803f1f1906661638214821f13e41d0855681cb03940ba810e83230944125417d880216041e380cf027d050e1a58e55109504fe1e38e0f0785042620d81550415041660786670705040e26e8101815206f207fc4e51b8103b625685ba81cf2cdc2c98d3881c7106c24b8c7c81c307bc11340d989f6075a069c28d0a6e15ea068c349064101c60e48070818b06bc30240bf82aa11c2007c00f02fa0bdc05f885f10b6031424a84990e99031617b82f3017e128c0be800f05f6211c42d815510be06d40b481c1122a29c205fc2f3017e0bdc15f40bf82fa0c3c251800f017e3b7c0da859f02cd02fe251800f020a1ecc0da82fb02fa0bcc0e087ab0f0e055415a8169153d02e612985111a96155205bc32f1c0a0dca058c53505dd028677a802b09f63722039c15508f501be340867f0c6e1b9423e405f862e09cc2bf405787ca30a202ac9fd0e31014617d8bf0809b3bfc13c8e36807702ac77a803a80970c543d2403b987a2c32016c0b9122d003e0be844905f60bdc1798247093606c42d7800f06d62904674811b15da35a4012801f01c203a4075803b123229cc02584650bd20cac028849512b627d45568143017e00b435d8bff0bae017c2448ce480970134674836b09b2138456384af035636e468383171afe02dc06989f5157e2ae44ad825f033e00b409f8ac51bae0eb47128ac88077003c52082fb05ee0dac08d80ed01d22bb424d81b10b5e128c0be8247007601440258055083a3724290846680ab13642578a4106d6046c0748ce917ca3e62025c2fb048e0bdc0be849b0946003c5208aed007606ac0d885af06d6046c074805109b212bc68382f3062e015c0128d69003e36e40698d7f01da33a4263804b176e34046eb83ad00aa0dcc3108b9517722dc451889b3177e097c0168e2480ab0bcc6e4823f1f01012e05b84491462012c050898500aa0ec435785e10cc60fe42b08bbe80ab2e3412f8b6c8097015c02a83cf0095015e0cd81991515012e54c89af177606641ed804a80ab26cc025c06f009600b4635813f18ae2a645c683071ba501465f18464807729041b5811b01d2038400f8ce9089213845ef85e9065600ec5f38f0109d6318c1d683fb04b2014453c8afb12ce280c026819909922ac2028c06f02e606444f28a2d146624fc0f583db017e315201dca4106d6046c0748f98801f06c42d784a3093605f417d82f705e6091c08f844b095e05a402b805508c201cc5248a6900de014405884e1148e2954048825304aa0cac0c88a6b14b6295c52e8a6707ae0cb412d81c9007603140078c8e8163014417982fb02d2292402a8247035613540de8bf11a0e0c5c53680b701b22524553800107a22974016819b04be04fc2ed81b714d501ce17982fb02d20bdc08f85af021202c40aa8ac100e606ac68382d9062e2a9a039c05105e60bdc17d8109016205543798169023e1384523809104a6095406880b504b22ab45628ab9156e2acc06280390392038c0d380ff00e5038e02880e30ede06a4081807281c7014408081a900e502c60588793021a1dc202bc2f302fa0bec0b482f7023e06c42d784a30936112402b83151e320c5c6938273057606f412c84e1148e02442a980e70212038c0aa817101621ea456b8b050a8a2bea073ca55149228f452e8a6f14d601bc0c880e7018a0f6c63d405785e605f417d844b02d212bc17b811f036216bc251849b048e015c27081bd016e034c06680d9154e072c16cc30502130b64084876c8397292451e8a5d14da2524000819b009a097c016813f14d606dc7128a6e836f0eb41da8dd714cd04fe1d884a680af0bcc0be82fb02d20bdc08f844917c6291c03a809104a609540688057016a09642a9813f14aa) (ReplayFast.packedGroup 6 0x241a37dc6fb0e023b4c381452b88da179c19a852a906b166c0b341dd9a5207721e2cd25090d033606683c480e71fe446f889b00e621fa416c22b0a4a088a3b3c767110d2026623846a8fef118c47847ed879e1fb457847f1978622e41f888f08f1b1e34517440d8a7e33721f3c3e708191fb621f8da08fbf2054405880f0f8a1da406288168f5b1f7c3d6837d07022e023efcb79132a0dfc5ba41dd89e617aa0b9c1dd125e0df44f880010fbe05cc52245eb9ce617ac01547e79bae153a3f2c38106fe2d8a3efca5106fa294a3eac4f31b911f4e1e18d4d079d1f361fb87b28e5b1cb441e47c3931e2db41bf8b6a8f6313ac318413f974e2ee41c089b2825702a409f407d825601f23d6c99706f626623c7cb03028a2a6a3a8c87f0fba21f43a888888f1b0dfc514476d8f1e1ec41f9878c8ecf241447b87fd11461eb447245458eda1d9c10985448ecf1d9c4c547af990621023d6c59b00e515163b685448f1f0fc41fb878e8f530d3469285f08f4f2f0c45c88c91de223c23d1cf811ea214f23cdcbf51a611e4e2a8855300f6121a3c5c0470c891e264bb8b2906fe2c9a108c04706c108363c4820d0422263a3c4c97f04322cca3bcc77912fd11a64638345116d119e23384688f0b09cc36a88d7118e23bc21889048f033aa4463477b804e006408e4779967a0df459f41318262077a3b9c4091b2e15821b8c37101311cb6417872d10711dc6059825a8edf086410b8211161115164ba897b0a8a25ba3b6c21704222c3c583854516151d9e4c9854513051d864c3837b13111d7e0a3894f07020df454a4399976a2eac2a28b5284671e843df83990ab608ca3aecbbf16e215bc5dc475187ee166c747474d825621fa399c8bd025621d2398c80d07122052397c88f045e20b2396c3491caa371a394c7e90f3223040d7891d1cf51c96117882e81a3139c068470f9ac20d02383c59d0da61a5c1a485030b1a290a349c5b71c0d08c62b885651b91060652085e719ee3ae425482310fe60602251c6930d4a128c6e246f385520e342b244f583ea16ec29a84f48ddb30c4047840309c1112622482b88dd334dc61883328db30a9c1528511069e0d5c01546d78b6e15fa367c41f1e52389a365c4eb1b911b266fb85128d8f11e477746c586a2159a360c5371d951886310811c8d770fdc02746b99a9a33fa358c27104051a863b986a08c6734e4552863312c902de05b8ee8877f168c1df433388020f2a125c3330495094601882508633009c18c462589de1892357c42110850cf6013833c83cb166c0f244718b4e11c2355c7af0ec206e43f846a18eba1f52342c04310a11a0e5c2899d06fa2df2208c043007e104411146818b2a0db42b346178bfe0e9409186168337165c0cd8f648cff0cd41b1c04706c519f61a483470f1519e62cc8335087a307a333c41d14820dac08985ae8bfb16c42fe40f3815603ca1b6c36d0a5d032e60480cb08d5199615c80f98b2e210c07c465586da195207cc2a50be203e42b344df884217c20c0c18109bd198e09d8f630846110a32fc41b094209ba32dc0270749196643788848caf07c46f2432186960c8232ac597054e3bba329c5931f1119361a9851288a31254228419b895a066a325cee109b9066e0cd85be8c930d4415285f08bb3125400e452d853e17621b7c36f0a591916780811c8c87381412e863d9cee02d231cc4291df518d629484408c6713bc27885f08c6316542c98ddd019118ae2768f0a8c53363c2a84627826a032213dc27b03f918961a7850c8ac3144c1a785608c4716041fec40507fa02d2310cc151e01187e1a58ea88c3b305478544cb863e132a30dce271efe059230cc41d08d5185e71383eb0bfd184e27d855083ab07542a946019a8a3ddc71345ff883e3e222fec5290b3117ee67e82ca8bf3107c2cc45f782aa20d22fac03f0889123e18880b4885b10ac21683a502ca123a194c019065117c608c85f08223164c08884428a2f0aa471d8517202d068e1e181a3078d14ae1b5852a8be73e0c221452b86be33a227ac52b0a5a13d46604451870e347a0b5c0eb02d504961b3812508a117c6089802a8bdb105c060431b86363cca2f5c4270b5d0c26075811c839f14a423d40bd861202f424c8155039d179e2368ce88bcb08bc72f45e3893231da2ecc22f0bb117860e982428bbb06d42edc07f00d5120e0aa841b090517661c4841b02aa18d424245d788ee351a2eac389178d120e33e8a36856b16f42dd82b50905174627984a5894a340a2e7c11902260f7620e85ae851712dc1ee4287850e0a2c05a45c19c2e0dc46ec44bb9c3217021dac4bb01690ebe579885915f5071e0e18147038e19241d783b51275173661b85c28b97089c66582248b8f089c1128041199517162c98e6c8b7308947eb8226819f033c04943db80fe280a12fc3db04bd03961ed80e481430f6c050403b87b600ea088c3db022116de1ed8ec48b630f6c71045af87b63b6a2d5c3db18b916461ed8b0c8b170f6c758458987b63c922b8c3db1a4114c61ed85308adb0f6c50c456b87b63d1a2b4c3db1e0d159e1ed8f1287f70f6c1fd456587b63bd22b0c3db1a55155e1ed8e2286530f6c194454d87b6343a2a3c3db0be902d61ed80b480570f6c015452987b62f3a293c30d19c1147e27c8e9c8a2f3db41654277895a3d94548848e824f))))) (q (q (q (ReplayFast.packedGroup 6 0x2443d680b51e7e20b22b9cc6d188a0f2a063c751018e0bc418a82f70eda064438189d9124e06a4366868f12322f4435a8d810ae609fc420476d8ea20bc417b876d05f21e123cecbc90f251e162768315038211e40d988431e7e1e923b6c0c705e20c5429c89d908f22e523a8c0c7000a0bc418a86330232044c29c85cb17921e4c213c9d90705031e00282f105ee0be47ac8427018e09cc4ec875111e21e14763890910d51d4623789d9062a07047b1823b15ce2a2c0a2879c818f0bc418a82f705f2070423b8f6313b22b9c54581450f3a17fc1ce80c6884f0bc47ac82b7000a0c5417b82f90676276421388f10e0616d623c846983821c1c39444279a4a13cc2cc8427084a05ac23485b48c03234414a80dd079516d60e081b30c8a014c02188e9110111a6279879f015d0cee15b87d510bd012e24380790f25001620482f1062a0bdc17c804b0572165c15282a7000a17844ec85b51eb20cec23443b7876e3da4300446988d21c0a19dc9d9062a11143b68d3f0382233c39d8f9102ca1d44366876713de222c5e88e850ffd001602582b9054e0a942ca859705e20c5417b854f000a14cc4ec833b088a15b402088db0a721ac246dcbf5015d0cee237833a8a67344c2998b4107be236c4218041126f3cfc111400585e20bdc02582b90b2a165c2a782a7054a0be449b81fb0d8e1024002876c926f0bc417b804b057216542cb854f070e0a9c1528409062a0be47ac89d90eda0d6c139887716f22f0c04f87ff1d7e22e23b6c315088a34fc2b681c1008204dc422876d14c22b9451081cd82ee1d8a002c4450ada07040028041026e2502025c2f1062a07344ec85b51eb224dc02545b5881206444938b910d9a2f0c5e889070b6a222249bc2f113b2102418a82f71eb2217c1ad870310ee2f0c5bc485f856e0bdc1788dc90232044c49285b0839b0adc0e6804b10ab13b433c8b4080970bc418a804b08de276419dc35b021721dc5bd404b85e20be408c81c108ee3d8c085885f00ca035402541cd88120bc418a82f7126e21540e681fb141a0cea1f4c3310a9d0cee29c835b038507ee6a681d50676153a0e6c855126e0bc418a82f705f2044c0e089391a2613b45a085ef06a210fc2f8893b062a07343f383e9092a04dc37a87bd0f7e1dac3dc827f03f524ee11087a4839b02cc0548551052a073411149398382102418a8539171e2ba4424876c90ab24dc15b82f1062a0be427987d50382191423c8855007e23a249bc2f113b124c60a08a849237246c446433986722fe475041a9918e232c6c688c481bf037c05a41a78352069a497cc450c9524b65a48b21049a2872215cc4509c10e8616b888682c3058421583a109210b8603d8079062a1d544ec82e0924b01e418a87550e421cfc3ac875713b2357248dc873105637f445b4919913e20ec47e8901155e220a48bc8c7118a158c465437f970e2e441bf899e922b36bc47e4725918e1c9444841c3970a070c5c748f1913623ec43f883911e2230a1cdc4f9025304a41cd490b89f2153a460c3a106810fd646088c907ea22a2040c995143a361404049099192156c465490595d60c8c5b0489d8a7206445d443838a720e0a43bc8f311fe230a435c89d11951cbe44d88f911f63be447a430790ee0c14183886a8d6308ac358822688d30d6c2048bc316f22d2c23488f30e5e23fe1a28349116523ce1a38349115123c655788f691db225475d883085c70b8c41748db968215b42a7439f8d5e1c547c8839f1c8d01565078054914f236446485ed0ffd200646d88cb0bda200244ecee31b4922663dd87870f7a1dac6ae87be8e77070439d488b85ae222a226c77f0f7e1d8c22687b2909306b442e475f85ae22223a0c9ef10b91cee2cd86ab12351ce618a81c1119e2764422409d862a1c4404e41c386f62df20aec1c3028a057239bc2d710e51c3e44e889885c7231c17188908e1727bc3b146ff838e1bf645387e28def0c5424189d90deb2a2c0a3899a8dd72e344cd837f170513063af8932817b02f426e8e9f0e1d02f67008848813b1b9c05681c1098202f4422809d0e6e1cec39c8740817b1bd437f870b0dee1bac05e86fc8217042c2ff4157862a07040ab88e993360534573415785ae055a471c76b0f0e1dfc3dd89251501233e3c3877f053e00143b587870f6e1eec2cd82e2914f2234439820f1159227642e889d06f6361450e489d95c60514543489995120514572488f8b2e192422040c7800a1eec3b587630f7a1efc3d9855b036a031a442c0a704052116422814d028a2532422ca75028e257a151c2a30ace04a442245058b3614120eac3731a9a02cc0ea48819b3a1d8a437c53510db3e042798a108e2b009c38a485f862a11dc03380050f39217616b87dc90b3266c1be8b828f3b12fc3ce8b9290ab102423c876d1719213e5eb822289071eec3b187a10f561e1c3db879109061daa425cec91e59212674d8340908b16541cd8566908708f42a847d18fd222fc44888a9021222f238ac3a11f21181646487bd0ffe239c30288a48aab3aa445e88cb0fd222fc32f88908533168414c439b87361552119c2330f7911863fd87b9118a1184470438f91c21c54462407380e623ea062c7ff1192239c45287bd018a23c2097c7d1025e0e3c24b88da8e0720fc48188a51112232455789068b4b15d445288890b4a) (q (ReplayFast.packedGroup 6 0x5f42cb82a702763e440d3848282830154178800513b20c5422482f10a6a144c2f382f705f204647b18e770b9601940478bd70666040c048857882071dac3db8791068e24b2061c0410bd2208c03240558186031c17c82f1062a0bdc002886f13b201540e08f5905720a9c07c81651a7e1d0446740c785ee0014178886f0a6a0be415b8047022610fc7ac8e770b8e01940f882e1005615b41ee834d0bfe3d8c37b40c38892001429a82f905e20adc08981191cee172c03281f1013a015c1ee8476812f025c0a481451475025e527814114e901b60de84e080af046431a403980ae0dda017cd611c02040c1bb401990b22dea002c019000a0bc418a82f705f20ac410280c7012e06444ec892716460e0c27f806d057229942cb8595007217842878b4f1e2a07240ef860d0c22183c626862d0ba600bc636821f0442289459d895116c218546ff86db18dd00be0c88927133e052c0178e1501861692065c3590d8901b60c88b2305ee0be417882b1040a03f402380cb00da17245cd8221120901b61c184ff03220d0c4cf8031030a2e2c0d8832b17ce28945c383d70f022e5c26884d717322bac0cb814d04a201b42e982590c1e09040ef81e1045a2d3a0d8c37f065e0dcc095835c830b35343f9837e819710fc5cb409785ee0bc406584ed012e0ae415282a70a65025e06584ed012e03d617c878a8197025c00c82f705e214e41ad80f505720e6c10840978032032c04b85391f360d641a88567057210f42cc40cb8032001407a82b9023208cc2e586b11792184a063c01905e20c5417b80c7019606444ec892716fe0e0c2888e3d0b2a13bc12182b9169e1c9478a8345030a2e1c5de88b511721b6c439418586fa0dec4cf8c451721032e00c82f705e22d0429c80f5057207ec06540f585ee0bc42ca82a510863cfc0d8822481970c544ec81c3188a1a0a063c01905e20c5417b84490232044c063892513b20e0c2b88510818f1124089811900322d04040c5390f3a172a024cee50e81006600282f10032276418a82f91eb2031c13980490686020407a82b90b2e0a9c7c880ca81eb0d6c1a1827305f20bc4108838d01971d9c6d7807281030cc4108836105720054020859700b71fcc02d8bf508ea1baa02dc3d9026e032a024cf59018e09cc178801913b20bdc17c804900b60ae42cb829b054e3e44040405b80923d6400280c704e60bc400c89d905ee0c5417c805b18da0f2443b8b77143a16b431b891b076231145bc405b85ee0bc417c80f501fa3d640d98243030a010c1e4887700b506160d98243023a03a4048889881eb03f47ac83c30f5a21dc41688d11e86016e496872c80930bc417b80191eb2031c02482b905360e5a024c2f705f2012463680c7000a00642e48c45079613743bd8e50809301ec7ac8005018e0bc400c89d9062a0be407a82b9054e056c1de80490ace0cdc02d40818ece01cc76382e280b70fbc153805b08ea020409d8e0c80b7165c139865509a211ac77283d500b61d9c0398ec70fd1056e3d68c0907b22fd207ac0c7000a0bc400c89d9062a0bdc17c80f507c60fbc4ec83150ef60eac0c28f6302b506160c28eb881eb1eb4752882d11a20f2a063cf590032001417c82f1018e03d40f480410466290415c8597054e3e445f685e90c960192119c43f0b9210aa0f4c2f113b20c5417b82f903d2290415c8597054e3e4409d81a709061c2407c41e985e2276417b831505f20cec08c8f630bfe10fc37b86ed0dea0f1c1f7808081eb3d6403d87f3066205cc21f80f50b9213820b9c07b057203e41db40f5887e17c427081f119e2088a063cf590032001417c82f10bce031c22481190bfe03d403285c9125d03d62f382f113b20bdc18a82f901fa04647b185ff01ea0fbc0adc091010103d61e180950dfe120a063c0050bce0bc400c89d905ee0c5417c8bf5018e11242f3813d18da2fd44ec8315023215cc2e48c4500ca38fc091870f1131031e2f387ad07de0f8c04080911dca198c09d81e901ea009c0ad40918dea135c422408184661eea02dc17309ae2a9a00ccf5b018e0bc42798d2905ee0be404082b9054e153c00c82a3073a03dc279876d13b213cc18a805b05ca01041118f3f17d604dc4a0870a80b7276413984f31a520c54048805b18da0f2c1f784f30a5e0d9c1c2868f0c9d006617882f709e6020415c854f1eb6031c0028d290a860c5417c820506b627641d18877003232521d1c4f30ed9006615382a50a2a2ce434080190d5a08f405983d907451ab65908b490d5a3eec0678b5c81033d6c06382f109e60bdc17c808102520844279876d0ae624dc36c46ad925a1ab45a440819eb6031c1ad82f705f20bc44ec82b709e60c540d9877b10ee1d44040876d97ae15423a8c47516f502062798d29040a17ac2cc805300861094111816b1e7e3cf45f58c47125a211404040c7818e001452082f1094b13cc17b84a4818f046417882f7018e07c419d84268e0721fc16b87b68db318042b98222884f13cc64a40c789e615445eb823d1e7a029c6dd4061913608bc41c4005800a349406382b90b2a1b6403080c705720a6c0028d2501f21c0c1788315084d1c0e17882f71eb20e5e13988f113b21c1c1714061818e0ae41528595000a349417b82f905e20a8c03088430aa23cfc427406198da01040308f5c81230e741cb8049010a) (ReplayFast.packedGroup 6 0xc44317422d88be036a112c0ef1df5084616681fb8f96088a0f8c4870056373c2a741e98ae6180411541e1801613f40158599087a04820eac5ff1b9e185a094cd3d023204a40ea41df9a7a046417c82a1001607562f881ef039b14e42e5400b869a373c00541c3890e16647c581ef0a510526388814883630a8411d82b8834f12a475c8cfd1b85065e272851a830b107c08b8f888307107c27985f9054e236c7c841779a0a0ad2051c35b188a019c3bc8bc10f6e15dc33e814516ce26940518a9282eb0b5c3b54173835a06e43fa417191ee22cc47a88fb13da237a0abc7fd0de223ba0a5cd4d1a3e3cac6bc8d5e8293121c2fc414592ce2be41be8af282830704355813792c2191c1c0844a825720043df410b8f6e230c46985ed0ff1040e463882f112237f443a40c7820e20ba061c8a70f79027621f8072812f22943ff88890f7a232425388e680ab1edc46188df113631c43fc40498f4e21dc5d04045876e0fb201ac78d127d00667008578802f14dc7864005812e001400c805b009200d417b82f9008a100400b8c6d00823b3a00bc0050032016c0248045080227e417b8055012e00d417c809d0356040413383c706620d8400b82030b6e088a04ec40113f234dc7258475095e1b5a022c2f1012e001400c805b13b200d418a82f9038211e45318ae702921d8c0bb817114462afc0228893198d025e01a8005003201241aa86af013a27e404b409d806a006402483550d5e02746f480a5012d02761788019006a0be402483550d5e027404bc5670571016e46e85950571012601a8055000a0124061805b1c821ac202dc035000a015402d804901863e1c358405b9e9a0242024c03500320014178831505ee0be429b8f7306b627640c1804914820ae402d80410bd232f46f4835f09ba0e7c770405b948204ec0d384431a7e165402d84d30202059471387e70905016e0d3876319f227ba024c019006a0bc417b89d905f234fc18a81c10092001400c80350a6e0d6c0c1844308ee0bc417b80551ee60be4467844d092a0ae42ca854f1a9a04dc30c40498092025a01ac0050bbe016c00c8055000a0bc418a82f9018e276401a810308023df46a68ea28207276418a810a806b0bc417c82f7000a015400c805b018e00d40818401079631b43e9410393b20c5443b8b7c806b0bc417b805500b6276417c80050032031c18a82b1020631b41108333057221dc1538a5f143a2c845ae8165026e093c55e89310069040e4ec8315020610047be8d4d0f59040e4ec831510ee297c4ca84db0296040c50e876309ae134c0ba87ad157a353467a4103943a297c57081490399031e18a81c108f227645318b7b15ce05243558763069205c40bb87950f0634443be405b8892006617c8019000a0154023809100e6016c119800500aa0064023809100b60adc17b82f905e210fc023831513b2031c0148f8708021bb47cb86ea818f044c023833506be27e401540918a6e05e4658405b80320be402d80738ef6084202dc019008e001402d85e900ca0a3c2bf405b803210f402a805b0d62309c2e3405b85f20bc418a82f700aa00641a189d90e76001402d8f87012215dc1dd82230bfe2f240e8855100e6024e36983e5122902464ec843f012235340958be481230c54375405b813a10fc08980470be215b44858157119d006606382f900b606cc3bd80050bbe03f402a82f1062a0bdc00c8c6d007e17242b98c450f96019418484dd014e3cac11e81410e1e040a00cc2f1000a177c06382f900b606cc3bd80fd00aa0c540a0809108ea0dd400c409185e2177c15b82f705f2051427e8243188e02443d68bbd0f3e15fc06786f50205024620084070122024c08141458d62075400c87ad0aee13441118bc90aa2164c40441418cb20c1c1e984e50692395428140c785f2016c02a82f105ee1dec18a847913b2031c0ea8019188a3a8a02dc00500aa046402d85e7028239dc2e580650d6200a4613837508762f020a0c11300b6179c09d805505e20be400285df02320c5417b814513b205042f381850dd2353c0b941858bce00bc21d87ad0bc2100400480910205051602d811902260adc0a285c9188a019427080a5087612220a2c05505e2046408982b7062a0bdc4ec81450882006421081d4828b10ec025859880b7001402d8e7702320adc02a82f10b96019435881d1062a27645ca84770f3e1a0a02dc00500b6050662282210afd016e178800500b6177c17b82f9188e1ce202dc2f105f2070408c8113056e0c5402d822100ca029424387a50876166202dc00505e2276408c811300aa0c5417b82f9013a121c3c9854f17ae353411185770f590156002853505e20c5417b82f910de276402a80c70282051473b8de910de14d47ac82b906b6165c153805b02f9051617c80470ef60b1a0a0c2f105f20bdc002886f00aa031c4ec8535062a144c0a0814518da0ccc4ec831510ee297c13982b905360f04171810302b7041c42e41458a6a144c17b82f110de0be415c822b054e0f040a280cf0802056c1e14145866621dc08189950296297a0a0c5350a260bdc178886f05f239dc36881b3048603f411588d1066621dc5a48ea90e49031e4ec831508f20704471884915cd0156178800513b214d418a80550282031c06182f705e20be40a241738dea120a0a2ca4110de14d47ac81730572))) (q (ReplayFast.packedGroup 6 0x7941a58ec9086a19b4305810081a3003403e805501020bdc24181e508ea0d6c1a4828501a101f6006808101aa0bdc24180f700fa0a8419d824f0fb605646ee81ef0542067c08c815300ca087c73b4153874e31a40a980b5037a1c6439087430e9e0d1c2154153814a0a3c20385f1066a071c260882a820321740d6817e80fb03dc15b80f701fa003404080d505ee120c10786fd068e07247b18c6902320ef43ed8159074e04042e4823300ca117c147807c820303f437e820f073e10b408081ab19e616ec125854d0131040607e86fd041e3d8c21681ab02020e9c0a9844109ae1bfa0a9cf87087e1ac410182230aee0a3c03640f79a7a0bdc040800d09060ae42248597054a03dc69f8443077a04f410a8cf30b8e25041108de900fa029c189815281ab0bdc040800d09060edc07e8113023231a415b830707ce0cec0cf81ef1bba0ce401582e11b9e0cd429c842908ce019462280d500060574415442989ae2fb43f643e781fa120c1eb820e876f34f4006808107ae1c0a00cc2b908920a9410a85390b8d003600682f70032016c1d8cda10bbd0066040800d003206cc634824301760a846ee82cd073303f423a83270a2608740a1ca09017b20c4232882e81771dec1d480fd07ce3d8c25784da80330ae469e8595027a144475e8343095e1b541db8a4a801b020417b800d0a6e016c46e8f4d02f200640898ebd017615c43aa87530e8e0da41cc400d810202f41508d3d0226067c75e8f3303de050c17080a5037a00320a1c119022610ec21f85990a2615c410e87190e7e1c844f38742817b02040a180fd022604641cf85710762165c324888f0ace33cc05e43b181fa0e7c08c81130ae219e4288414385722c4c22485970752032c2f0844319e60032040c08105ee1312051c9350d9902061d8808108520ae422580ed08e6364c0d982f718d203f42dd80a3097207ec2db85511412138c4158839028620ba225c539095110a65a08da105710ec604082f70e220ae407e8c69022604640e180ed038205d4202885d08961cda040c2b901fa02043bd83b104e6015436a86c30cd61a541c788f31555020615c80fd02260464214808103860c1e38c87090e7e1d3c3a481ad1069020615c8113023203f41cf848705ee02042a883070a9d020615c842902260464040442990aa0ae214fc429182d0a56373829e801b0294055829500190a7e7ce87190e7e275c39a40d18fba1fec3f087e90fde1ff43fc85a9053e106406844af8b3a12bc3cc44db90961b3445f88c7115223143518db486430c843bf44d38e6e187c25dc2d710e90c863c3829f0641079643a88bf117a2314461889102062f4c14f863703c912be2ce88bf118e1ccc454838912250c863bf87910f721e843cc85a909ca105c190423f8f7a1e443dc87a10f561ecc3dd841b092e08fa254c4750951085610a85bc89530d6c43b8ba6891705cc3f587f51d2a1fba235c83110663a5441b445f835a2bbc4ff8a77119a01fc546417582ea209a226c6fd03822174225c1730bb510b62cd834708561f743fe87fb0fd61f843f785a909ce0a7c20d87b4885706b403f89ff087e280a063c73710ba05cc5018a5500fe031a13bc4ad020210b413b848b0cb60592202c76b0f221d8c2ee87b287db1d34469420f8ff221fc46f820f11350f9e48188b91112236441f87ff11ce14b445243e58382166c355891e87c722cc46f88d311ee175447543d990ee03f46348a270e590f5e2cd85ad0da618dc34b891b1b8203fc27388fc813f027c6b8883687a720f46d7883887831ef43b587910ec609fc1f9807f121a15d203ec7dd0f9e01f43f543bd986e16f209dc1c1006e1ecc3b1879108c61e6201bc13b006d003638c87090e421d540068756876f3b244f443b1983e2d021d1cdb31b62027a12dc75f0f7902ee11e8c130166096c2e140978176025a1cfc7190e121cfc39a820f0e910726414876b104e1f3c1078832806f11cc717400990a2010c004808f078602a47414031869e34f4023863305f21e2c08e850b0b960df431983ad09fe081423a8b2b16ae0724018821b19762dc401b8a3080632cac27f8205056208ac4d98cf100622c0a19fc33f062e17ea1cbc49517f90e0e06d8ee107ce01b21bec5931df6094661c847882630a8442a8d3c806309440188130869b0d442f841b7819637220d1cd050a9e38146eb40e1805607bc1be80e080bf0a8401581ef00be0b22042c2f905420974702828b0c3a374405a85b707fa0f1c1e18c6d010a0d340db802a80470a8412e8e051a0a37440d183fd0026008a1c0c1ef1e65073e08c81cf0be10dfe08c811303c10df62bb822286c30a3c105435d9e823ad467b433b9e66305418d416f9e823ad40b7433789fa39d2072c0e511810cc617c82f11a7a06cc16381fb03e6154c18a832b880a16aa0a8c55302a20c52163c2f9058d08de69e81130232121c15082f905e2107c38a85f103de075c11b831705910b8e18b82e2862b15fc10e85788047008c1b0812083f72f5c6098f3d03f60b3a183cbd706120a2479e8029060d0c262bf8c450445028e7b1877b0366364c07681270b76070423984b919c616dc2bf840b110a028a183cf6109750b960798f9b05c704e47a542e182260464015833500ad0b1e15082c91a7a0bc4648821084cf14e411540079e86324400381d6849f) (q (ReplayFast.packedGroup 6 0x5ba065c00505423d0416381f3067d031e006800505ee001c035809f18d203f4032813106b621dc0ad80b782463ae2035c06508ea01ac1ad887702a603f43bd8375173a3aa4040c8bd06d22312035c065001a001c00282f7054204c415c8c6903663684121845301d60e647994065800e003400282a102a60754017c711046e001200bc2c70009001e0068017000e0d6c43b802f113a001417b80c102a631a407e82c703e6056c1b0831507fe02d2017c00d000a0bdc003801702a600bc3bd81b3058e07ec0a8402f800a0bdc13988770d1e1b4c36f8697058e1cbc13a80b6802f00340028007058e078c17b82a1057231a407e8131033e0c9c2ef85110a260644271821d0782017c0178db307de005c1d1402f920e1ffc0d6802e802f1a3c36f8191002e00bc2618f0e80bf16743928922805f1a3c02f869d0b42146a00bc8bb1e2a241c1f98b54800f005c0068005000e0bdc15080c11a7a03f4634802f0196166c295807d02e6017c272815880bf227c3fd816711c1015e002805f188a0382017c41d02ba2da200bc00d000a001c1508131013e14ac6e480fd0226046427184f909f6121c1af8ddb17f20294205806502b20502003c13b001a001c08480930195001e0038153005e177c0238016805f0034002800702760bdc0a98c6901fa00bc1a18e3d03f60e64163402f8322212c0408780800f04ec00682f70182054c0898119000e01ac0b88109005e04bc25f8477174900be006800505ee04ec060815302260464003806b021205c40bf81ef00ae00bc06341098196166c084868f06f21a741a388b5116e1f2445540c79822024c063417f82a60034002811302ef0a847994171801a001409d82f70182054c0898119000e01ac7c382a1013a0b82084c8bb04d22402049c59b012501ae2b888dc800f00340a9811902760bdc00380cb01fa31a403581910a7207341c18b2f146a304421f8b5b17520934280883d105620c441487cf021220ca003c0050232044c17b80c1054215c4288843f069a0e0c0f781d7025e12fc0e08007186e2d92065c0cb02e104ee0068005026204ec0a9827301fa21dc2aa4153801a027a09dc00d000a0a8404f811302320b940e140d589422ff2065ce6711f502de0f781f31085027e69e8004801b0bdc0068d05013e00340bb80c101960a840a980d5016e19fc63480fd027621dc0adc1c108f201f40b98af281ab032c150800d1b92138c61c8153013e05dc07e80c1016e03540acc59b0daa1b4c30486971b8222c43f1888d1bde22b20a9cd3d0197003404f81770182056405bc05b0bbe14dc46e804702f216541a68cec813f032c09d815b019604ec00680b71a7a341407e8c690b7a0bfc0e080c508f201f40b9891d013e326c35f40b7819604ec00680b708f20f8205bc0b70276054c065840918d203f40e084790ef6368403e83a902e60ebc37e40b78572165400680cb054e04ec2cb8511016e1b1a065c153001a0a2c060813b01960a846e484e302ba03542cd8bf70d1e370435a88b9116222d435d88b682bb13bc27885f11a79032e006828b02a6032c0acc3d701a9032e060841d0196044c08c8571036e1442065c2b9019611120a9c153027604c400682a10a3e056c6e4828b09f634f407e83070be1054e006815302b204ec0adc35b081214e443b8ba317860fd43ff87f71171056627681a31681054e09d800d0516054c29c83e50e061b3463c80e504d222e44588ed50f21054e2768b410bde06da09dcc3900190406060857081ef0c4c2de40e5913e1fec47080bf1105035645988f711361fe446f806102aa0e242a540d191ee226c43f8d911071018603088f6818f23dc44d883911a623d4117836916a102ee7648dbc8103231427487d0808303940154037898a0ae2006c0410102003401b82a103aa1dec0d982f718d203f407681c100fa11cc05d82bd074a031c19d8621002a00fc550819900cd031e32988dc81770034040803701da0a8402081d508e603f417b8c6900fa07040cf8173123a2b5c5018acf049a027a020cd3d006f00dc02080bb08e60bdc0e080fd18d201f40ba885d0e6e05cc1ed40bb806e00340208081083e185c08981190bfe00a42b68bda80fb07042024041806e0034040827708fa11d4256861a806f0bdc006807d0382175c23980410e060c840638c6d012a005401b40418572165c2ca82a5054e14447c8813b008215b203ec00d03360ae2006c0bb01fa01f404082f70542067c00680d103661dec217859909fa0ec423980c51096136c392892081a3020403e82f7018202ec63482a1001a070408981191e6607bc19c85f10a52373c19a834109de120c0b9847715e6247457d8af91406122c1d9837b1cae22c2035c483038205cc1f1859b0d9a122c23586a300d601fc45c88b5111a063c45b40c18eaa1c6439f87210e861cf43a440bb9a7a01f6006808100fa030407e80bb0e06134c19040bb81fa0bdc05d8c690392177c22683431d521e62060c07d001a020406082f701fa31a40e4844d0905030607e839f0232044c2b888dd047e0bdc634844d039101f6006808100fa0bdc060805b090603540ad81e4818308fc42e84bb1d92030203ec00d00670ae42cb8032801b01f4006808101a20a8419d81ef01ee1dec19b40f79a7a034603e800d0102034407e82f701ab015424181c90dfa) (ReplayFast.packedGroup 6 0x32c173405f800e16c42fe86570b31016e03087b707da244406840579b5e00ba025cf59000d00de20f85d70e221f1c2f8402f87421eea011c137064626343f28760800f0bc417c8006802f0c142f2400d90f60b5c3d54007801a005c0178023006e012c00282a1000e34f416381ef02de18843bd805e8097001400388dd0cf61b0402d84ef023a11e41124037801a0014017801705ee0cc40034023804603f401b802f001a0bdc02582730d8619a404e812b00ca0c1479684650b1e23b2025c00d000a008c0178007002e237433d82c703e6047407483171e9500de01780171a2a09cc006802305ee001c11d8037038211cc25f812f16021d9418f837918ed00de23a80730dd100be00b800d004600bc08c8113000e001431982f705420dfc005802100ad00be01181190226001c00680050c66005c15081c3005e27e43ac87530e7e1d3c3a4874b0b420c142cd85e280630a8418d4017804600c40068005006e005c003877b00961884070805f808e1a12025c00d006e008c0028031058e07cc17b80170542067c0c8805f000e012c6cd8317059633f407483d51d7215840e0821d0f49012e699877b0096011c0a0404b8ef603f408e864501d20024165834305fe10dc0d44037801a00c4011801705ee00dc0c881b308ea090c095892b165a2d641bc804b008600fc519806b049a1daa025c11d072e3dfa01bc00d0062008c07e8017032211d4095884b12560192018c023001a001400386330232044c00b82a105ee07340f781e0802f003400282f7000e00c404f8037002e07cc07582a10096011c01f860104cd012e08e80e91df900de1508dc9022604640254031800e003417b8023006200dc13980fd047604c436186cd025619a45e8838f1cf215746d887ae806f0034011803100672d04276878a8063001c00282f702260464172804b0c6604a2011c09f001b0bdc003800d00660a8412780370122381404980850046003401980910542001c1278e05012600c2042c0070542093c70280931b920464005863309fa008404240939b260ff436b4091806e00cc150824f000e0034048809301461884023804307960cac1e440a3801a00cc01b800701220a84018c19f000e00c42ef40938542001c0898f330c6607bc1bf40918542093c6c983fd062a023e6ee82cc806f34f4019c00d0066341401b85bd01ee06541448308806f003402d808f00aa00dc049806c811f00340198e05000e0a2c20e808f0226046415b80c7001616647248109001210fc777408f8066001c61c81c105720a9404780f880db09cc44888750e4a028a019c00700da0034093803301221c0c52580938692024a036c033001a024438180bb149500ce006809100da1c0c00384770066049c6a78343012500ce0198f6300da0034003847701221c0c2cd81c1018616b40728637068615cc03387630efe02fc3d540e58b361b4c2d686970c6e2aac072403380da00ca047c215052901b60068007011e11d4036408f801a001c0a8811900da10fc047406d88020d84036408f86662344105808e82a327e43324091800e19ec048400d85ee0032065c897014605543ee40c390e20b5c3c3409d9122356444a40199d9210d2006c0070032003406580c3013a08040708d3c813b030c065800d00320a840038d3d013a051e06285b500a9027612784b101b6027429c81e88187030c065c00d0032001c31980eb1a7a34143bd80cb0283002428840cb8ef60d5c3c5837d0239025e1b48ac2801b0064150824f000e34f407e8097018606cc3bd823d019606c400680ed09fa188420a84730f16010c7968601141220ba065c1311bba120406541318ffe1ef40d68604819709cc07e85ad109619043f4882f0f3209fc0d683248187006469e80fd000e077c3888306812f006469e80fd0542001c31984751bba0b3404b81c11a4a032c06181c10262019c10d8c45043e1d72098c1410ed5032e23a80cb0189025e00c82a1000e03ac1de8d3d0c661dec076842f0b3200c400440198262006404b8c3908f20f8402a8469018904c600c8097083a14e4063c0c70232172c6138214818f112415c85c7054a085200cc0970032096c38180c708e611a2063c01900663d8c04b870302ea070477986b504b614e423b878f0f9a2f3200cc097003203b402a87071495006604b801901fa031c388839e818f006408c81cd0a72001c063843f1dd208cc0e7822b15e207b42a380da818f15cc0f481ed0d61025e0038633012e03ac61c847907c2031c09880c481d718cc5a084ed0bde0d3c1ab8645028e0ae204bc0070c6611d404b825b01d605d43a28141800e0e3431981c108ea05040a382b901fa1ca42ce86cd0d46119446a8895031e235a0a3c5951cba159a0a0c633168208ec1ab82a3057103ae12d81c108ea03ac39480fd1d920ae452185951d01025e003863308ea03b40638097028204c60988a4b08c216742ac8db08283001c5a084ed0bde0d3c1ab85670572153c1ef83bb09c206ac5f585c9044504ee29c8477160504c63fe88a311ca231c63887ba8213364c27d81f081d7070412d80cb90961ca2063c82710521f3c417876b10660c04253400785f2001a035c191136a051c6ee8a9c80cb3c7c0d4404986b6102423c8048800f0bc4003400d9f123ad42cc4007800e00340358065018e032a070c2a10366)))) (q (q (ReplayFast.packedGroup 6 0xa84018806b00961dec0d984fd08aa0b32025c0310016001c150806b053e001405d828b083a05ac0258c81013a0182035c0bb001609440058007054200146e48c390226046431982ed190214fc3b987ec8063001400380bb00160a8428f80310a7601ac0368d05000a14ec1498b350fbd01b60d9853b052633842588e05182632041b9809d1ce204740218003100901ae150851f000a372461c8113023213ec2438bf9078a32041b980a5081e1fb2018c00b00f200ca014c833105220bc014876a80170bc4003803104ba02ec002800b0366028c0fe82f7047a3e0401b85230a4a19146408475002601a43c583fd013101a6757877b06c602642bb83d8806f131c177402998e21f3a005c0070062097405d82a1000a044c08c80290c660bdc0058f3315422f5c1c5806900d616ec01b80c480d70bdc00382a104ba0014064841f017901a617b80070542002c00289f9005607dc0e88c27019617e42a8818a805302ec00382a100d20754014832900d607dc2f882f7018100a605d8007054200c403481d504ba001403581fd004200a4613843b087a0bdc03680bd818a16ea036c25d000a1f6c64080db0a9a0dc2035c007054201aa034c1190226052417b82b480630bdc00380bb006201a407080d101460a840758e4f01fa03bc0028473052601b405e810b03b209e458e40ef81da02ec00380e1054200c403480eb01a21dec217859900e60022075c77b09e608ec73a40e185ee028c01880bb01fa00141498c6917ae0384239814281c3001c150806901462f5c7c080bb00621dec00280ed024610bc6d4806105ba120a068c4eb01631e2c28840a3800e02ec150808e80d3001c05d803100ab06cc150800500aa3cbc02dcddd0595015605d8005000e0a8402a80ef01d2032202ac177000d00c617b803080970a8400281d31b1e3cdc2e18c9905a100c600382a1017601a4194804b00aa00dc01880e101a2016c21e8593052e04842f84031800e02ec068804b00d2015402d85930aa22f5c018405b800e0a8422087c70f51015600382a1017601a4194805b000a028c2c9841f016201540fb831a80ab01542f840e1848230dc3b885cc8163150418740a380d2001c05d811902260a842cc85af09e60152034c05b009607040688005052602ec29d80a3088201a409d8b71136622843ad40a3800a108421e8c810161016e05d800705420344073805b1b5210f46fa405b8176046408980070542016c0a481d480b702ec00382a100b61664125851080b7001c07080ba809703440028007052602ec08c8113054203b406d81390966320402580a300b61bb40df85410b822f0457883bd0496155c26a80ea80b7028c00382a10176012c194800501a23204089813901da0a4c63480f70b26016c18783bd052e17c405281bd01d5016e051805a81ef046472140eb8006119c37740a38176001c150804b01da36a41258df48097001405d80d11902044c09c80ed009614ec075824b0842028a025c0bb022604e407680eb0496001402540eb800e0a8400280c881cb000c4c8871a81c3001431840d1800e0a8405d843b0b32001414981190226034427987c71b5217f41de854100ea000c39040d1817600140898007027210ec15080c8819710e4090853d08ae1f4c063c4d107f60c442df40c5915e12f414880ad0b15030e0e0875b160502fe79785bc817734f400340b18a7e028e5e08ceb027d027e3e2880d00fe201204ec29307f101b6149881d100a202c129806c812314f42bd408583a6091203cc00509da17bc0db840c80db08bc5a2406583b21412030c293100a207440587c504a6205411781551569017e1178dac80b700142a04057869639f202ac7110181012e29f8512809320746d78818805f33542bc400d800a14fa003c2d5000b0bc4003800d000a0a840fa82c9005e012c0248da301e5012617c804880970be400282a1000e07d4166816d005e003417b804900f201ec05287190e421cfc3848749199a06f40d681551b561d52024c007054207d416681351eb20bdc02582c703ea08441278e05016202d40398beb01ba18046fc8048809704641ee402f9a7a0016002800d1a0a0be402b804b005e0adc02d402f85f200bc02b804b8096001c0028055028d015e0028c39001900be02582f7000a00340038c3900aa017c17c8057005e36bc1a1896280bf003417b8005000e13cc1c987d480b703f40068007083a044c08c81170f8e0e7c2fe40558a6a16f407d8312801b019417b800d00aa012c13980d10e0e01b202bc7f911f220e403088eb113621fc0da827f0265003617c82f7001a015c2eb800d083e016c2f087110096015c0898119030a017c2b3838d0395016e0068183000d01562e88006801b001c006805b0009003602b8007010a003415081f51e663d6400f82f900aa02c42da80c4810b001c00682a103ea01ae79981131a79003617c805700d6012c17b802f0e06166c36686770b5a18dc0ba80c3045e00346fe80cb10fa324c43c406b894a001a02bc05700cb001c02dc2a103ea0b346ee8d3c80af0be4003800505ee3d6402b80ed04e617442d686370d861a54068810300b6371c44387fd017e239202dc6d50cd6399444a4057800e001409e8f5905ee174407683bd00b6166c02b8343089203f40898119073e072402f829b0b5a18dc01780c3045e) (q (ReplayFast.packedGroup 6 0x4ba00dc005021201c416c8071009e001406881230926166c74485a101fe141c0618b6f003604842b1812900f62ff200dc005083a3a24091849309fe13e400d812a825f003c08b40c3800a0344134812280f717647614071809e0014068812301fe01c412e80051c0a02d41348b6f01260ff4007807b01863092038c00501a2048c74485a10926166c03881210ac604a45fe871308a23b0a038c00501a2048c1348b6f1d1203fc249807102573b0c094c4990b42166c3478c770d120c7c6a44071883a003c69d80710736224c0b28cfd0596005401d4127831a097a07fc00501a200940588123092601145b78347058603fa022c0b102460da423b8493022a01140e0845906ea37c2058c85705b61e82038c00f0161013e0688071009d048e09187b880e300140f584930b360fdc0388e89061a1a3c6d985750d120c8c103407187ee039438b87b8809f001406881eb09260fdc2cd82bf0d861b343478db30aea1c5c34a8c790d6a098413f828306460c743bb87050f7218ec7a78cbf009e157c6ad819d00e1048e16d8862822b01142b48355022a111a07bc3f70999034606881f5024614d41b780f71b6e0c2c2dc40f781a2048c06b80050a6a02fc7ca812681af07d429a836f0b7609742db83b50afa035c07b41278242124c2cd8e89024e0afc18281b90e2e39ac1f787d6824f1e1c3bb8f210ed5048e00280d103d6124c09183f70b3615d41918e450c75048e2cd868f0d6a1a243618651000a3a240fa83f71b66156c09084f30a5e0d9c0918d990709048e5e6800f0ed504867438864822f1dac16d882482232c943cc40d1800a0344084c1090e0e214a084c2db0e0e1e62068c00508ee00940fa81090a521104221810b01a2046a085c2ad01d22f52068c11101a215a2084c0150be6165c799410389461a72080c1a11aa103ee182855d01f31a6473740f78a6a08a205fc1f5017d03be20b8edd08c903ae2d0855d0da609b46d240e58aba36ca070c49d0996321a06fc04f1cc211c206ec0050191030e1a180c281b73a5c0ab40d1865e14ba061cdaf09fe030c1e940c9819603242cd86d30d2e032c6ad80d1068e20aa065c59b019639f441d40d183b614046e0884c8197166c2848e7d10c503261a388b4818b33bc69e40c38a122192060c30d0a2d02c620e8d231a7602c40af80a0817f14d47af4013842e004a01dc03b062d02f62e382270bea172a00fc2a1003e03cc55040b38166398a05dc3171dfd02e61868e3a804b00941558380816305841cd40a382aa367a04ac39d1a06025204ec401073a0f1c12a857e8037006c0b14099883e08e42094095873a14f40be40859e8a281a03ec2a11e8213cc17881a680f7003c17e40798b7616f4259848e80ef0d2c21a407583ea109a039c4f30b1101b6236818080d7009c31c402989ee00a2022c42108f500b627680b88043107c0108045005901a60678e350b01019e1a883590e22159418c85710bf101865a084ed06b20d442b281c308461662025c369145101262f78b410c5600c201bc4771a9d00ce20e83511df600c61ac8351046100b60108d4480530aac14b402394820dac20e846d1ad23bec08d40219ad2185a009cc3f005900360fb82971a4e3baa005c8a900fe20ba004c27904a5001e17c82f105ee0034003800b004600245eb8f81017600c42de838b187207040fc82a1000a00dc291852516d237243c58c8108f2105404c806900ce1bec1fe400985ee002c68280bb000a001c149800d004607e40058e0500420704004803f008600a400980de805302ec00480430016001c150800d1ace008c5eb8f81008e214401084088013001c005800d004602ec01882a11ace2f5c7c0803304e6008436986970382001414980fd0c8a04742718523026a00a4001809518da002423383431d52140c3cb4033800a001c149802317ae02ec00681f700160a846b38dc9187217c429181c100ee01d4001871b0e1a1c7c140828c80630a8427586cb0161008e17b80230066001c006800b0542001405d8049187216ec23c8c8100e638a401b80990aee00c2024c02301760014019802108f21504025402385ee001c0058c39001a0a846e484f7083a1f540198d67000a178405d8113023217c45fc807500f602947a2806300c2148401183c906861d542a28048804702940e0840b06be008a030c07501c900ce00580070542003436584eb016202ea006c033001a001405d81b3017d00ce002800d0016001c1508dc903a202fa006c00d01760084003877b0016381412e82a1000a0b3409a87cb023a004c02380b508f20dcc01880dd013100c60e0820d0eb60512010cc390015003617b8033000e00c4006800b083a02141458e05054237247418c3904ba02ec07e8005059a00847a282911fae325c06e8d1900c211041a1807d05ba0122030c43f08b614f41e74021800e0974150800500c20dfc29e80210c45018600382a1059a002c20e8dc9000a31a4030844100d60cd401084fc80d704641508c9f05c1018661c843f08b6320429e83e5025a000c19688031cae1f02019c007001600c414580bb0232044c1508dc90c660402018c00700160034702825d01760a84002851f1b2602d40188033012203744c040318542372427d85f0801b0bdc05d800b006230e4002800d00970a4c6408991018500c600380bb0016) (ReplayFast.packedGroup 6 0x7469e81b3054202346b382f1000e166c27981dd1e822da4029878b008601b403a81d900b60b2c0318f3b01420d2c038401d8542199a00bc07705f201dc17b80170012015c014801c807f350c050401d803601dc00384ff007e016c04681d900ca0a84178819f1a7a03f404781f900060054021804705c6166420a801d00c70ccc03d401d803a028201fc76901461f12001c0771a7a006c178808d000e031432280e90a463d2c0788f3b0106000a014c017001201dc15082f1033e0a8469e8029065217c200bc07705ee01dc150800909e60c6c178876c801301dc17c807700ae005c004806305ee00fa03ac59305421154116406d8ed21f1440a880b101e06b40838166807f13fc00d8077000e0254150861d05e2023469e80c50ef606cc023804306ba214401f881d101e20343988de680c701dc17b801b00ee015c00b808d08da290400482a1000e0bc46e482e1033e074416480f11e76020c504400980ee0a8402b8017010e0bdc00482f100fa00fe00d808d03b201dc150800709fe34f40d9807500c60b2401f8f3b00d9021e5208113083a0dac2444009803613fc03e808d00120a4c0ec808680fb006c3e2807700ae005c03e82f1102a202c00d80770ed206b42cd84c902cd005e03b82f9002d016e16e8798802f016c03b82f7003601dc003808d05e2005c0ec80a680eb07f41388090802f208440d8075103a202c2b18016812b14ec0048293012d016e03b82f7003601dc04a805a80c7006c04681d900ee001c06280e9059e3c6479d806300d9025627f859b003601dc0038057013203f404682f1013a025464081130232121c314853d025902563b488210f8a204c40581ad0cbe205404a8ec11019027604684ff013a0024149808703b2208440d807501f6202a053c63f00c9028e40985ed101d015e03b82f700ad028616e8790811b0284402406f85e20a841648f3b0af5015e03b82f900ad019616e87ba80af028c03b82a10036166c1788d3d01fa015c2e781b300ca02840ec85050c7e138c7a080db10da02bc7c0852518260b22032c707101d015e03b8d3d01fa001c178801b00ca015c05081d90119015e2cd881710421f14407881b1016029c0378057102a08ec406406580ee001c1788d3d01460a8400d859b0226107408c8dc90912138c05380650141029e410881b10163c5c40e40a380ee0be403b80070036028c0538ef30dbe0b743df87b30f4207fc3c340a785e201da051c75b0b36205c4108ea71025028616e876a813b207c16e87bc813334f403b409783222dca046c59b0a0a1b0c2c684e50cd210cc46240878a762c7a037c3050932028c0aa806e80f70a4c0048541163d01de00d877480eb16842d1881080b70a8417c82b90366016c797808e80e7257410c8acc80e32c6410c897280d701ac036c76f07a225b2035c2130412085c4be401b800a1cac00d405f8a4e0302027c2ab03de074c06c40218d3e11c200ec6b300ed006e00281090036001427f801d14820084090806d1d86013c02f806b057e141c17a81e680d7001461c8e890246158c2f383430046126c353836516de08bc1c38401011a045a02fc41d03ea01c2027c005003a006c010812118723a241b58a4108da013c00281eb0ab6139c20e810b02362c5c5b782e90229008600d801d06d629042368021017e01ac050833d1215008600d801d0bce0d0c0028c391d1211b40f58021024613942d0855d15561a445e8869b1cb239e4656819705fe12541604021803a006c1b5841d03ea01cc279836c803b008416c8021000a02c400d859b1d12168c03a812300f6021c090856300be001474485630b46001400e84950b661b8434f87c8810f001417981231d1202c42cd84ff01ba100404c8ec31d5a3c2203dc021000a3a2403a80b100f600140f580c3024501d600280b10b460aa40fa8db71db23e2c17f8ddd0b2613cc2228121068604040f580718a6a02f2010c01b00e2008403a825d0fb616dc10580b480eb0014058801b00e200840768ec302460afc03c80a7010e0bec03a83fb1846032a043c0a9000a13fc22c816902aa14e41bb809680eb0bec0644021800a02c409185a70b363a2403a81210ac6008402fc0d51d850086002812101a23a242b185a7057e13fc02f802080eb0014058812300ea3b0c0028e891e123bcc3384075800a048c20f807504d202745b740759d12048c2cd81eb016603941f98b6e80e30014058801b00e201d407680051d86106c090801b04ba1f6c05a82bf01fe0fec043845902aa166c366826f1b5e19dc24a8343090a13741c380cc810f09741fd87db010e02d207fc0051d86106c09082bf0b362dbc07f85f708b103fe7618389057e0bec26c811680e307d400280b100e2048406885350b8a02f2068ce890b46166c0f5855b0e262ff41c384950942347c7614071800a02c474485a303ea166c27980711d861b0c250841b1d2619cc17f82cf024a14ba043c0870df1008608b82fb00421f24200810280f7001409081231d1202c40f5807b000a07ac09185630162006c27f841f01a22dbc1ca853906ee0c0a068c56309ca2c5a04ec401073a02740c382fc8187001474480c300f73b0c250807a81870014744855d09ca02cc58b8b6e8167107c7448d2f092a01ee1b4823480e313cc0fa8265059e0c5c693810f0165013e09181eb0a92))) (q (q (ReplayFast.packedGroup 6 0x1e401682650806291c02880350f121f0c7068013135e15bc4da40159eb200dc7ac812303d63a242ae84ed12860bcc22c80b1057e252c7614011801607ac0008f590246098c1a980e712ca34e45a085130b2a004417f80151d12031c07683cb078606241d583eb09b9004628b8010802b396437080b100420482008c2c90596087407484110235002e00082fb00160704204847716de07ac3f8892915fe0c8c77b400b807611dc073811f0382124c23f80630d422952000c77500761aa40058015187200ec00b85370016005400880231d96000200bc0150076002c0f581231d12005c5b783f30032396c072401988da00cc2f3401783d6048c7448117002e396c2ae8db0802f11b402c400b8076005400b80191d5e002a00cc7db04ba02d42db84071c0d002e01d8017003a005472d86c10016006442b80291099006672d800b002214dc6a0801b106222ac3f5834500fe043436a8ebf147e19ac1c3814f0922006200dc5371cb6002c72d8e2d0565002e008853700d2350400d88bd010223143f488cb0016169c2d6860b005e280418f8da51a2a245a017c7e9034a00bc0bd8a2b029e128424688be802f00ec35480168053105c7484017803a00a400b400196de045c22c811f08fe0002014c0b10222048c72d803c802f007474480b103d60444091855d082e11d41b480171d222dba00bcbb31ed6380400b401d8076005400e8eaf0a6e3d34326817900362d7c01580b1022e048c5b7836900520044744845900d201fc17e890f0d8619cc51483bf1d863aac25584d10d2500a608b853702f2012402f83bd02420afc1178b52803b00ec3548015003a215c431803b10ce20940148869007e21341f98bcd0d6e194434f8adb08e20d0c5a08120807f0094020803e8053169c2ae80f91cde0bfc18286b7057e1a7c15486e30135007601d86a9003a167c0f58123022e00ec03080288083039c1a980c70796022c093403f85fa0184060401d9d1207ac00e8122807b1b343378e451be500ee00183cc806f11d423f811f006d000603f800118da033c1154037832229ba014c121018215642748da7057d005e77483c2802b124c01d80290006005400b8861100e219c01b8d050a6e05e4024853110c6215c00d803d08de2ec201ec53702f23d345af8053009d00de29b817910d200443ec8037084a00f472d885308c62134330867b0c4a1bcc24a802b1b5204d46e1403d8a6e3d345af82310ad615943bb813509d6052c0d786190596218c24a82ff007d00de4348857093a00dc72d803d10a500de4128053006e21341a183f10c0e19741dc4017802a01143ba80570082005c21284b701ae1ae4759401780ae097402080170a6e0af431e40498b7a3d441868c12802f0af427a859f0006234c47a88c306d2169c024801711ed012612e85bb092a024c47f8c188083341402485371e9a014c0208b5f02f2013e36780370056019c1754041883e13b402785f90e461e6c156856507d20102022c7750092011402b801100c711e40384045802a012420f804500ae14dc7a68b5f02f215940158da9029639c425a8062808b005402480530b3e00a40228011006e0d0c08b8b6f0c061162022c59f120e011446c405388ee039a022c7f10db900f621886d4802b00a401e880710ce005400188610a6214dc022806510c6215c237801b1761011600188610a62218c29b817910b63d345af85290aca166403284ed10ae219424b85a706d20abc022884c802b216c001886100221f640da88691a921a2400a8e5b0d1d0056001886100221f640da88691a921a1c5e884990a6e05e47a68b5f0a5200ac2b280150c5604d44328bd51da2218a00ac8690006218442b80151b52218a01ec7751d8600f402480570a6e01b432185370a62167c715846f003601dc03d8e45183a014c455407b892e30745d88053116901de46288bd0b4e0da41c840718222070422c811f1c9901b629b81790a623d345af85290aca166427184ed00ca167c09180b10182038c14e82be80cb3814031c5b70af5015e01481ea80a71064162404980063a3201fc5a11aad00567848675002900f601481eb00063a3400884591d123b0c24c845c805300a401dc2050ee900a62498029007a201a014c3f7005200ec35483f7007600f44318825179a1ad435b86a50d3e00fc34785830b0a396c02480b90a0e078c276851b0ab20482024ce5b104a211c0c7804910c900fe01e882507ee2f3435e868d0d6e1a7c339865110c603dc42b85830b0a161c1b48c1b099e0e1428e8519089e127c0dd826b142900f62cf80f68077000c01d4029800600f435483f70052160c2c2859f10d2218c4128bcd0532157435b82ff060a1a7c423851b05521b8a014c3f7005235dc41d402987ee00a46bb8840807b0fdc01dce8b1aee20e2014c3f701c9009e58d821704122624598803d1b1e285c1268b42803b167c075401b85be3ba4286401789d203ba00ac6e50ce61a2c0704009802a009c09a803b0b21000e00d807700060bc439f80070eb203cc17b8305010a1c82001c07705f201dc17b801b00ee0a8402b8009002e00740468d6705e2166c69e80290006010c023805300da214403281d9007e016a029c2f1016d000e00480770542015c00b801d05e200a40cf8d3d036617ac08e8003026a3cc2014c4ff003601dc02b8009002e) (ReplayFast.packedGroup 4 0x3c418b8d2700d606f4041825910421f1440d87690f4624cc0d6881d00ba064c2b18e1115a100260008013001e0bc400b8007001234f40028c8105ee023417c8d8f001606cc08e827b03fa010c13881ab0afe1e8c4998a09011a11e42688e4b0036006402d821700e616740a68014801734f41508005083a372408c8c270015005e0008013001e001469e82f1000e14fc36480090ac200c41934013802e003c7578012801b13ac15082f10019004e00082a1002e004c047800f03ee13ac6d484df01ea007600286c8802f000417c8016803702844064019901e2084405881b1e46207200bc0130002003c00b800500321ec46d0851080330bdc63482f1000e00143d8808d0a2210fc774801901420b7413e87bf0f421ee43b1878706d20c1403f80271e76287a00cc81b1026027c02540178002003c009863300a900563b1827d0491004e69e8000801f0004002800310320b743db400180021dd2005c59309de1594313802a80030004007800a8023013405d400b80160004069803a801700ec0058f59024607ac5b780b107e60da40088b4100c20d0c0828110802307ac5b783f301be0482005c00105f6002c01d800103d63d6422c801108ea047c00a82f301da16ec0128169007212cc1438013048a095c044825d0169004e1d6824709da)) (q (ReplayFast.packedGroup 2 0x4422a8075038a1e92005c2a1000a000405680ab014a372c164800701e50026395800080070004001870105b60b7439380050e390006004801300020a846b3800f1d5e13ac6d48f0b1a7a00740038047001a00aa004c001000a0bdc00b808d000e0be41788d3d05420ac400182bb1902002403782c91922) (ReplayFast.packedGroup 1 0xc002800105a9000e169800180120be400080a50006002417b80051e8a002c00380f30542007c2758da905e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24389 : (runProg 6 (evenMask 217) (s24389,get4 s24389 0) p24389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h76 h79 h82 h94 h96 h100 h119 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s24389 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5056 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z6939,Z968,Z968⟩,Z2070,Z3451⟩,⟨⟨Z268,Z5498,Z268,Z268⟩,⟨(R u32 Z1200 32),(R Z7204 u82 82),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2318 u46 46) u61 61),Z3741⟩,⟨⟨Z446,(R (R Z5868 u60 60) u124 124),Z446,Z446⟩,⟨(R u32 Z1554 32),(R Z7483 u44 44),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2570,(R Z4028 u76 76)⟩,⟨⟨Z679,(R Z6816 u52 52),Z679,Z679⟩,⟨(R u36 Z1831 36),Z7777,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2930 u118 118) u128 128),(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5192 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z7004,Z1015,Z1015⟩,(R u121 Z2117 121),Z3519⟩,⟨⟨(R u7 Z316 7),Z5580,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),Z7294,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2413,Z3789⟩,⟨⟨(R Z490 u76 76),(R Z6477 u44 44),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u32 Z1614 32),(R Z7531 u82 82),(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2642,(R (R Z4248 u60 60) u124 124)⟩,⟨⟨(R u7 Z723 7),Z6857,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,(R Z7808 u44 44),Z1914,Z1914⟩,(R u57 Z3029 57),(R (R (R Z4874 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5312 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,Z7056,Z1073,Z1073⟩,(R (R Z2183 u110 110) u122 122),Z3619⟩,⟨⟨(R u7 Z340 7),(R (R Z5772 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1349 28),(R Z7379 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2451 u79 79),Z3840⟩,⟨⟨(R u28 Z549 28),Z6731,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1706,Z7634,Z1706,Z1706⟩,(R (R Z2718 u100 100) u124 124),Z4420⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z6889,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,Z1963,(R (R (R Z3261 u119 119) u125 125) u128 128),Z4904⟩⟩,⟨⟨⟨Z179,(R (R Z5406 u60 60) u124 124),Z179,Z179⟩,⟨(R u7 Z1139 7),Z7140,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2233,Z3677⟩,⟨⟨Z387,(R (R Z5830 u60 60) u124 124),Z387,Z387⟩,⟨Z1461,Z7453,Z1461,Z1461⟩,(R (R Z2506 u110 110) u128 128),Z3883⟩,⟨⟨Z635,Z6785,Z635,Z635⟩,⟨(R Z1762 u100 100),(R Z7704 u119 119),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2834,(R Z4745 u76 76)⟩,⟨⟨Z890,Z6911,Z890,Z890⟩,(R u7 Z1997 7),Z3380,(R (R Z4977 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5100 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z972 28),(R (R Z6955 u44 44) u82 82),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2077 u100 100),Z3456⟩,⟨⟨Z289,(R (R Z5506 u60 60) u124 124),Z289,Z289⟩,⟨Z1215,Z7260,Z1215,Z1215⟩,Z2336,Z3759⟩,⟨⟨Z456,Z6029,Z456,Z456⟩,⟨Z1566,(R Z7490 u82 82),Z1566,Z1566⟩,(R (R Z2586 u52 52) u54 54),(R (R (R Z4044 u60 60) u76 76) u124 124)⟩,⟨⟨Z689,Z6832,Z689,Z689⟩,⟨Z1879,(R Z7785 u52 52),Z1879,Z1879⟩,(R u57 Z2937 57),(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5233 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1021 u92 92),(R Z7018 u44 44),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u121 Z2125 121),Z3545⟩,⟨⟨(R u71 Z322 71),(R (R Z5715 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z7299,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2428,Z3806⟩,⟨⟨Z500,(R Z6673 u44 44),Z500,Z500⟩,⟨(R u1 Z1663 1),(R (R Z7557 u44 44) u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2660 u119 119) u123 123),(R (R Z4306 u60 60) u124 124)⟩,⟨⟨(R u32 Z761 32),(R Z6865 u44 44),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1922,(R (R Z7817 u52 52) u119 119),Z1922,Z1922⟩,(R u57 Z3033 57),(R Z4879 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5339,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1077,(R Z7064 u44 44),Z1077,Z1077⟩,Z2189,Z3647⟩,⟨⟨(R u7 Z344 7),(R (R Z5786 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z7394 u44 44) u119 119),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3866⟩,⟨⟨(R u28 Z558 28),(R Z6744 u44 44),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u36 Z1726 36),Z7652,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4644 u60 60) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6894,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1975 u110 110) u118 118),Z3322,Z4926⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5417 u60 60) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1146 7),(R Z7154 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2240 u123 123),Z3710⟩,⟨⟨(R u65 Z415 65),(R (R Z5837 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1475 94),(R Z7459 u52 52),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u57 Z2518 57),(R Z3974 u76 76)⟩,⟨⟨(R Z649 u79 79),Z6790,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u36 Z1773 36),Z7713,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2850,(R (R (R Z4766 u60 60) u76 76) u124 124)⟩,⟨⟨Z942,Z6919,Z942,Z942⟩,(R u71 Z2016 71),Z3386,(R (R Z5019 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z978 28),(R Z6978 u44 44),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2081 u100 100),Z3491⟩,⟨⟨Z295,(R (R Z5549 u60 60) u124 124),Z295,Z295⟩,⟨(R Z1229 u96 96),Z7267,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2346 u110 110) u125 125),Z3775⟩,⟨⟨Z473,Z6185,Z473,Z473⟩,⟨Z1597,(R Z7503 u82 82),Z1597,Z1597⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4060⟩,⟨⟨(R u7 Z707 7),(R Z6837 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z7790 u119 119),Z1897,Z1897⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4857 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5283 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z7032 u44 44) u52 52),Z1044,Z1044⟩,(R (R Z2157 u44 44) u46 46),Z3591⟩,⟨⟨(R u71 Z329 71),(R (R Z5736 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,(R Z7309 u82 82),Z1288,Z1288⟩,Z2433,Z3825⟩,⟨⟨Z518,Z6716,Z518,Z518⟩,⟨(R u65 Z1692 65),Z7581,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2693,Z4312⟩,⟨⟨(R u32 Z772 32),(R Z6876 u52 52),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1928,(R (R Z7828 u44 44) u52 52),Z1928,Z1928⟩,Z3231,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7074,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2215,Z3654⟩,⟨⟨(R u71 Z364 71),(R (R Z5800 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1393 u123 123),(R (R Z7410 u82 82) u119 119),(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2485,Z3875⟩,⟨⟨Z602,Z6757,Z602,Z602⟩,⟨Z1746,Z7660,Z1746,Z1746⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z4703 u60 60) u124 124)⟩,⟨⟨(R u65 Z853 65),Z6898,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),Z3351,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5429 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z7173,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2290 u76 76) u100 100),Z3718⟩,⟨⟨(R u65 Z424 65),(R (R Z5850 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7463,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2542 121),(R Z3986 u76 76)⟩,⟨⟨Z653,(R Z6795 u82 82),Z653,Z653⟩,⟨(R Z1813 u100 100),(R (R Z7728 u44 44) u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4791 u76 76)⟩,⟨⟨Z947,Z6924,Z947,Z947⟩,(R u36 Z2041 36),Z3422,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5181 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z987 28),(R Z6988 u44 44),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u57 Z2089 57),Z3501⟩,⟨⟨(R u7 Z305 7),(R (R Z5570 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1234 u96 96),(R Z7283 u44 44),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2404,Z3782⟩,⟨⟨Z486,(R Z6277 u44 44),Z486,Z486⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7514 u82 82),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2634 u52 52),(R (R Z4116 u60 60) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6851,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,(R Z7795 u119 119),Z1902,Z1902⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z4866 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5301 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,Z7038,Z1064,Z1064⟩,Z2164,Z3613⟩,⟨⟨(R u7 Z335 7),(R (R Z5750 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z7349 u44 44),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,Z2441,Z3829⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z6723,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z7597,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2713 u100 100) u124 124),Z4392⟩,⟨⟨(R u32 Z777 32),Z6885,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7844 u44 44) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z4896 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5391,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z7103 u44 44),Z1129,Z1129⟩,Z2222,Z3666⟩,⟨⟨(R u71 Z368 71),(R (R Z5814 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7438,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2501 u110 110) u128 128),Z3879⟩,⟨⟨Z620,Z6764,Z620,Z620⟩,⟨Z1758,(R (R Z7684 u44 44) u119 119),Z1758,Z1758⟩,Z2826,(R (R Z4732 u60 60) u124 124)⟩,⟨⟨Z877,(R Z6903 u82 82),Z877,Z877⟩,(R u7 Z1992 7),Z3357,(R (R Z4950 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5479 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z7198 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3735⟩,⟨⟨(R u65 Z431 65),(R (R Z5860 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7470 u44 44),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2550 121),(R Z4010 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z6804 u52 52) u82 82),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1817,Z7771,Z1817,Z1817⟩,(R (R (R Z2925 u118 118) u119 119) u128 128),(R Z4798 u76 76)⟩,⟨⟨Z961,Z6934,Z961,Z961⟩,Z2054,Z3428,(R (R Z5045 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5066,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z6942 u44 44),Z969,Z969⟩,Z2071,Z3452⟩,⟨⟨Z270,(R (R Z5501 u60 60) u124 124),Z270,Z270⟩,⟨(R u32 Z1202 32),Z7227,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2319 u46 46) u61 61),Z3754⟩,⟨⟨Z447,(R (R Z5869 u60 60) u124 124),Z447,Z447⟩,⟨(R u32 Z1556 32),(R (R Z7484 u44 44) u52 52),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R (R Z2581 u52 52) u54 54),(R Z4036 u76 76)⟩,⟨⟨(R u94 Z681 94),Z6818,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7778 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u57 Z2933 57),(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z7005 u44 44),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u121 Z2119 121),Z3522⟩,⟨⟨(R u7 Z317 7),(R (R Z5582 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z7295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2423,Z3801⟩,⟨⟨(R Z492 u76 76),(R Z6489 u119 119),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z7538 u82 82) u119 119),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2643,Z4274⟩,⟨⟨(R u7 Z725 7),Z6858,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1919,(R Z7810 u52 52),Z1919,Z1919⟩,(R u57 Z3030 57),(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5325 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,Z7059,Z1074,Z1074⟩,(R (R Z2185 u110 110) u122 122),Z3620⟩,⟨⟨(R u7 Z341 7),(R (R Z5777 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z7381 u52 52),Z1358,Z1358⟩,(R Z2452 u79 79),Z3841⟩,⟨⟨Z551,Z6732,Z551,Z551⟩,⟨Z1712,Z7636,Z1712,Z1712⟩,Z2719,(R (R Z4548 u60 60) u124 124)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z6890,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R (R Z1971 u110 110) u118 118),(R (R (R Z3263 u119 119) u123 123) u125 125),Z4914⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5410 u60 60) u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1141 7),(R Z7141 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2236 u123 123),Z3696⟩,⟨⟨(R u1 Z389 1),Z5831,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7454,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2507,Z3884⟩,⟨⟨Z644,Z6786,Z644,Z644⟩,⟨Z1763,Z7705,Z1763,Z1763⟩,Z2836,(R (R (R Z4749 u60 60) u76 76) u124 124)⟩,⟨⟨Z917,Z6912,Z917,Z917⟩,(R u71 Z2007 71),Z3382,(R (R Z5010 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5113 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R Z6957 u52 52) u82 82),Z973,Z973⟩,(R Z2078 u100 100),Z3458⟩,⟨⟨Z291,(R (R Z5508 u60 60) u124 124),Z291,Z291⟩,⟨Z1220,(R Z7261 u44 44),Z1220,Z1220⟩,(R (R Z2342 u110 110) u125 125),Z3760⟩,⟨⟨Z457,Z6041,Z457,Z457⟩,⟨Z1590,(R Z7495 u82 82),Z1590,Z1590⟩,Z2589,(R Z4048 u76 76)⟩,⟨⟨(R u94 Z692 94),Z6833,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1893,(R Z7786 u119 119),Z1893,Z1893⟩,(R u57 Z2941 57),(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5266 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1022 u82 82) u92 92),Z7019,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R u121 Z2126 121),Z3546⟩,⟨⟨(R u71 Z325 71),(R (R Z5723 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z7300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2429,Z3822⟩,⟨⟨Z503,(R (R Z6697 u44 44) u119 119),Z503,Z503⟩,⟨(R u1 Z1666 1),(R (R (R Z7562 u44 44) u52 52) u82 82),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2661 u119 119) u123 123),(R (R Z4308 u60 60) u124 124)⟩,⟨⟨Z769,(R Z6867 u52 52),Z769,Z769⟩,⟨Z1923,(R Z7821 u52 52),Z1923,Z1923⟩,(R u57 Z3034 57),(R (R (R Z4881 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5367,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z7070,Z1079,Z1079⟩,Z2207,Z3649⟩,⟨⟨(R u71 Z361 71),(R (R Z5788 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z7398 u82 82),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3868⟩,⟨⟨(R u28 Z560 28),Z6749,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1729,Z7655,Z1729,Z1729⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4668 u60 60) u124 124)⟩,⟨⟨(R u1 Z823 1),Z6895,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1976 u110 110) u118 118),Z3326,Z4927⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5421,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1148 7),(R Z7159 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2241 u123 123),Z3713⟩,⟨⟨(R u65 Z418 65),(R (R Z5841 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R Z7460 u119 119),Z1485,Z1485⟩,(R u121 Z2535 121),(R Z3976 u76 76)⟩,⟨⟨Z650,(R Z6791 u52 52),Z650,Z650⟩,⟨Z1791,(R Z7714 u44 44),Z1791,Z1791⟩,Z2851,(R (R (R Z4782 u60 60) u76 76) u124 124)⟩,⟨⟨Z943,Z6920,Z943,Z943⟩,(R u71 Z2018 71),Z3388,(R (R Z5027 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5163 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z981 28),(R Z6980 u52 52),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2082 u100 100),Z3495⟩,⟨⟨Z297,Z5550,Z297,Z297⟩,⟨(R Z1230 u96 96),(R Z7268 u44 44),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2347 u125 125),Z3776⟩,⟨⟨Z476,Z6209,Z476,Z476⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7508 u44 44) u82 82),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z4082⟩,⟨⟨(R u7 Z710 7),(R Z6838 u119 119),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1898,(R Z7791 u44 44),Z1898,Z1898⟩,(R u121 Z2961 121),(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5290 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z7033 u44 44) u119 119),Z1046,Z1046⟩,(R (R Z2159 u44 44) u46 46),Z3593⟩,⟨⟨(R u71 Z332 71),(R (R Z5741 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1291 28),(R (R Z7316 u44 44) u82 82),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2435,Z3826⟩,⟨⟨Z519,(R Z6717 u82 82),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z7584 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2696,(R (R Z4362 u60 60) u124 124)⟩,⟨⟨Z773,(R (R Z6879 u44 44) u52 52),Z773,Z773⟩,⟨Z1931,(R (R Z7829 u44 44) u119 119),Z1931,Z1931⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4887 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5380 u60 60) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1110 94),Z7075,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2217,Z3658⟩,⟨⟨(R u71 Z365 71),(R (R Z5805 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7411,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2487,Z3876⟩,⟨⟨Z605,(R Z6760 u44 44),Z605,Z605⟩,⟨Z1755,(R Z7671 u52 52),Z1755,Z1755⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z4704 u60 60) u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z6899 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),Z3352,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5462 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7184 u44 44),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2291 u76 76) u124 124),Z3719⟩,⟨⟨(R u65 Z427 65),(R (R Z5852 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7464 u44 44),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2544 121),(R Z3988 u76 76)⟩,⟨⟨Z654,(R Z6798 u82 82),Z654,Z654⟩,⟨(R Z1814 u100 100),(R (R Z7732 u52 52) u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4792 u76 76)⟩,⟨⟨Z948,Z6925,Z948,Z948⟩,(R u36 Z2042 36),Z3424,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5185 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z6990 u52 52),Z1002,Z1002⟩,(R u57 Z2095 57),Z3503⟩,⟨⟨(R u7 Z306 7),(R (R Z5575 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R (R Z7288 u44 44) u52 52),Z1235,Z1235⟩,Z2405,Z3784⟩,⟨⟨(R Z487 u76 76),Z6313,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1605 u79 79),(R Z7515 u82 82),(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R Z2635 u52 52),Z4124⟩,⟨⟨(R u7 Z719 7),(R Z6852 u44 44),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1903,(R (R Z7796 u52 52) u119 119),Z1903,Z1903⟩,(R u62 (R u57 Z2970 57) 62),(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5305 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z7044,Z1067,Z1067⟩,Z2166,Z3614⟩,⟨⟨(R u7 Z337 7),(R (R Z5752 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z7351 u52 52),Z1341,Z1341⟩,Z2444,Z3830⟩,⟨⟨(R Z543 u76 76),Z6725,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1701 65),(R Z7604 u119 119),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2714 u124 124),Z4396⟩,⟨⟨(R u32 Z778 32),Z6886,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1951,(R (R Z7845 u44 44) u119 119),Z1951,Z1951⟩,(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),(R (R (R Z4899 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5395 u60 60) u124 124),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z7114 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2224,Z3670⟩,⟨⟨(R u71 Z369 71),(R (R Z5816 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z7440 u44 44),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2503 u110 110) u128 128),Z3880⟩,⟨⟨Z621,(R Z6775 u44 44),Z621,Z621⟩,⟨(R Z1759 u100 100),(R (R Z7687 u52 52) u119 119),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2827,(R Z4733 u76 76)⟩,⟨⟨Z882,Z6905,Z882,Z882⟩,(R u7 Z1993 7),Z3372,Z4951⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5486 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z7199,Z1182,Z1182⟩,Z2295,Z3737⟩,⟨⟨Z436,(R (R Z5862 u60 60) u124 124),Z436,Z436⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7475 u44 44),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2551 121),(R Z4012 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z6805 u82 82) u119 119),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1819 36),(R Z7772 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R Z2926 u118 118) u119 119) u128 128),(R Z4799 u76 76)⟩,⟨⟨Z964,Z6935,Z964,Z964⟩,Z2058,Z3430,(R (R Z5049 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5071 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z6944 u52 52),Z970,Z970⟩,Z2072,Z3454⟩,⟨⟨Z286,Z5502,Z286,Z286⟩,⟨Z1205,Z7257,Z1205,Z1205⟩,(R (R Z2320 u46 46) u61 61),Z3756⟩,⟨⟨Z452,(R (R Z5871 u60 60) u124 124),Z452,Z452⟩,⟨(R u32 Z1557 32),(R (R Z7485 u44 44) u119 119),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2582 u52 52) u54 54),(R (R (R Z4041 u60 60) u76 76) u124 124)⟩,⟨⟨(R u94 Z684 94),Z6830,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7780 u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u57 Z2935 57),(R Z4822 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5206 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z7008 u119 119),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R u121 Z2121 121),Z3524⟩,⟨⟨(R u71 Z318 71),(R (R Z5584 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z7296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2425,Z3803⟩,⟨⟨Z493,(R Z6585 u44 44),Z493,Z493⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z7542 u44 44) u82 82),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2649,Z4276⟩,⟨⟨Z758,(R Z6859 u44 44),Z758,Z758⟩,⟨Z1920,(R Z7812 u44 44),Z1920,Z1920⟩,(R u57 Z3031 57),(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z7060,Z1075,Z1075⟩,(R (R Z2187 u110 110) u122 122),Z3644⟩,⟨⟨(R u7 Z342 7),(R (R Z5781 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R Z7384 u44 44),Z1378,Z1378⟩,(R Z2453 u79 79),Z3854⟩,⟨⟨(R u28 Z552 28),Z6733,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u36 Z1723 36),(R Z7639 u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2735,(R (R Z4584 u60 60) u124 124)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z6892,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,(R Z1973 u118 118),Z3318,(R (R Z4919 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5413 u60 60) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R Z7144 u119 119),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2238 u123 123),Z3707⟩,⟨⟨(R u1 Z392 1),(R (R Z5833 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7456,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2509 57),Z3885⟩,⟨⟨(R Z646 u79 79),Z6788,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1764 u100 100),Z7707,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2848,(R Z4750 u76 76)⟩,⟨⟨Z938,(R Z6913 u44 44),Z938,Z938⟩,(R u71 Z2010 71),Z3384,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5146 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z975 28),Z6973,(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2079 u100 100),Z3488⟩,⟨⟨Z293,(R (R Z5540 u60 60) u124 124),Z293,Z293⟩,⟨Z1221,Z7265,Z1221,Z1221⟩,(R (R Z2344 u110 110) u125 125),Z3762⟩,⟨⟨Z459,Z6057,Z459,Z459⟩,⟨Z1592,(R (R Z7499 u52 52) u82 82),Z1592,Z1592⟩,(R (R Z2607 u118 118) u122 122),Z4056⟩,⟨⟨(R u94 Z695 94),Z6834,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1894,(R Z7787 u44 44),Z1894,Z1894⟩,(R u57 Z2945 57),(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,(R Z7023 u44 44),Z1030,Z1030⟩,(R u121 Z2128 121),Z3547⟩,⟨⟨(R u71 Z326 71),(R (R Z5730 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z7303 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2430,Z3823⟩,⟨⟨Z514,Z6713,Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R (R Z7563 u44 44) u82 82) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2664 u119 119) u123 123),Z4310⟩,⟨⟨(R u32 Z770 32),Z6869,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1924,(R Z7823 u44 44),Z1924,Z1924⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5371 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z7071,Z1082,Z1082⟩,(R Z2210 u44 44),Z3651⟩,⟨⟨(R u71 Z362 71),(R (R Z5794 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z7400 u82 82),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R Z2478 u46 46) u64 64),Z3873⟩,⟨⟨(R u28 Z563 28),Z6755,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1743,(R Z7658 u52 52),Z1743,Z1743⟩,Z2764,(R (R Z4686 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6896,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,Z3335,Z4931⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5425,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7163 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2269,Z3715⟩,⟨⟨(R u65 Z421 65),(R (R Z5845 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z7461,Z1487,Z1487⟩,(R u121 Z2538 121),(R Z3979 u76 76)⟩,⟨⟨(R Z651 u79 79),(R Z6793 u82 82),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1805,(R Z7723 u44 44),Z1805,Z1805⟩,Z2878,(R Z4785 u76 76)⟩,⟨⟨Z944,Z6921,Z944,Z944⟩,(R u71 Z2021 71),Z3390,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5170 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z6983,Z982,Z982⟩,Z2083,Z3498⟩,⟨⟨Z298,(R (R Z5557 u60 60) u124 124),Z298,Z298⟩,⟨(R Z1232 u96 96),Z7273,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2401,Z3778⟩,⟨⟨Z484,Z6233,Z484,Z484⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z7510 u52 52) u82 82),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2613,Z4084⟩,⟨⟨(R u7 Z713 7),Z6848,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1899,(R (R Z7792 u44 44) u52 52),Z1899,Z1899⟩,(R u121 Z2962 121),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z7036 u52 52) u119 119),Z1049,Z1049⟩,(R Z2161 u46 46),Z3595⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5745 u60 60) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1302 28),Z7332,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2438,Z3827⟩,⟨⟨Z535,Z6719,Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z7586 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2699,(R (R Z4364 u60 60) u124 124)⟩,⟨⟨(R u32 Z774 32),(R (R Z6880 u44 44) u119 119),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1937,(R (R Z7832 u52 52) u119 119),Z1937,Z1937⟩,(R (R Z3233 u61 61) u64 64),(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5381,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1116 94),(R Z7078 u44 44),(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2219,Z3663⟩,⟨⟨(R u71 Z366 71),(R (R Z5809 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7423,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2489,Z3877⟩,⟨⟨Z609,Z6761,Z609,Z609⟩,⟨Z1756,(R Z7681 u119 119),Z1756,Z1756⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4716 u60 60) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z6900 u119 119),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),Z3353,Z4945⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5471 u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z7193,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3722⟩,⟨⟨(R u65 Z428 65),(R (R Z5855 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7466 u52 52),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2547 121),(R Z3992 u76 76)⟩,⟨⟨Z657,(R Z6800 u82 82),Z657,Z657⟩,⟨(R Z1815 u100 100),Z7769,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4793 u76 76)⟩,⟨⟨Z952,(R Z6928 u44 44),Z952,Z952⟩,Z2044,Z3425,(R (R Z5040 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5188 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z7001,Z1003,Z1003⟩,(R u121 Z2112 121),Z3505⟩,⟨⟨(R u7 Z308 7),Z5576,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R (R Z7289 u44 44) u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2407,Z3786⟩,⟨⟨(R Z488 u76 76),(R Z6333 u44 44),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z7518 u44 44) u82 82),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2637 u52 52),Z4168⟩,⟨⟨(R u7 Z720 7),(R Z6854 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,(R Z7799 u44 44),Z1905,Z1905⟩,(R u62 (R u57 Z2971 57) 62),(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5308 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R Z7049 u44 44),Z1070,Z1070⟩,Z2171,Z3615⟩,⟨⟨(R u7 Z338 7),(R (R Z5759 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1346 28),Z7362,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2449 u79 79),Z3831⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z6726,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u65 Z1703 65),(R Z7608 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2716 u100 100) u124 124),Z4408⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z6887 u82 82),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1954,(R (R Z7849 u44 44) u52 52),Z1954,Z1954⟩,(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R (R (R Z4901 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z5396,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u7 Z1135 7),(R Z7124 u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2226,Z3672⟩,⟨⟨(R u71 Z370 71),(R (R Z5821 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z7442 u52 52),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R Z2504 u110 110) u128 128),Z3881⟩,⟨⟨Z625,(R Z6779 u82 82),Z625,Z625⟩,⟨(R Z1760 u100 100),Z7697,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2830,(R Z4735 u76 76)⟩,⟨⟨Z887,Z6906,Z887,Z887⟩,(R u7 Z1995 7),Z3375,(R (R Z4964 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5492 u60 60) u124 124),Z247,Z247⟩,⟨(R u32 Z1193 32),(R Z7200 u52 52),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2310,Z3738⟩,⟨⟨Z440,(R (R Z5864 u60 60) u124 124),Z440,Z440⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7477 u52 52),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2556,(R Z4020 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6807,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u36 Z1822 36),(R Z7774 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2927 u118 118) u119 119),(R Z4803 u76 76)⟩,⟨⟨Z966,Z6937,Z966,Z966⟩,Z2059,Z3443,(R (R Z5052 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5086 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R Z6950 u82 82),Z971,Z971⟩,Z2076,Z3455⟩,⟨⟨Z288,(R (R Z5504 u60 60) u124 124),Z288,Z288⟩,⟨Z1209,Z7258,Z1209,Z1209⟩,Z2332,Z3758⟩,⟨⟨Z453,(R (R Z5872 u60 60) u124 124),Z453,Z453⟩,⟨(R u32 Z1560 32),(R Z7489 u82 82),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2585 u54 54),(R (R (R Z4042 u60 60) u76 76) u124 124)⟩,⟨⟨(R u94 Z686 94),Z6831,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1871,(R Z7781 u119 119),Z1871,Z1871⟩,(R u57 Z2936 57),(R (R (R Z4824 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5220 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z7012 u44 44),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u121 Z2123 121),Z3531⟩,⟨⟨(R u71 Z321 71),(R (R Z5586 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z7298,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2427,Z3805⟩,⟨⟨Z499,(R Z6597 u119 119),Z499,Z499⟩,⟨Z1659,(R (R Z7548 u44 44) u82 82),Z1659,Z1659⟩,Z2655,Z4292⟩,⟨⟨Z759,(R Z6861 u52 52),Z759,Z759⟩,⟨Z1921,(R (R Z7813 u44 44) u52 52),Z1921,Z1921⟩,(R u57 Z3032 57),(R Z4878 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5338 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z7061,Z1076,Z1076⟩,(R (R Z2188 u110 110) u122 122),Z3645⟩,⟨⟨(R u7 Z343 7),(R (R Z5784 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z7388 u44 44),Z1384,Z1384⟩,Z2454,Z3861⟩,⟨⟨(R u28 Z554 28),Z6739,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u36 Z1724 36),(R Z7641 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4616 u60 60) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6893,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1974 u110 110) u118 118),Z3319,Z4921⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5415 u60 60) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1145 7),(R Z7148 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2239 u123 123),Z3708⟩,⟨⟨(R u1 Z398 1),(R (R Z5835 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7457 u44 44),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2512 57),Z3886⟩,⟨⟨(R Z647 u79 79),(R Z6789 u44 44),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1765,(R Z7708 u44 44),Z1765,Z1765⟩,Z2849,(R Z4761 u76 76)⟩,⟨⟨Z940,(R Z6918 u82 82),Z940,Z940⟩,(R u71 Z2012 71),Z3385,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5155 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,Z6976,Z976,Z976⟩,Z2080,Z3489⟩,⟨⟨Z294,Z5545,Z294,Z294⟩,⟨Z1227,Z7266,Z1227,Z1227⟩,(R (R Z2345 u110 110) u125 125),Z3763⟩,⟨⟨Z461,Z6073,Z461,Z461⟩,⟨Z1594,(R (R Z7500 u82 82) u119 119),Z1594,Z1594⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z4058⟩,⟨⟨(R Z700 u110 110),(R Z6835 u44 44),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1895,(R Z7789 u52 52),Z1895,Z1895⟩,(R u57 Z2947 57),(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5275 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z7027 u44 44),Z1032,Z1032⟩,Z2131,Z3589⟩,⟨⟨(R u71 Z328 71),Z5734,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z7308 u82 82),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2432,Z3824⟩,⟨⟨Z515,Z6715,Z515,Z515⟩,⟨(R u65 Z1689 65),(R (R (R Z7566 u52 52) u82 82) u119 119),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2665 u119 119) u123 123),Z4311⟩,⟨⟨Z771,(R Z6874 u44 44),Z771,Z771⟩,⟨Z1925,(R Z7825 u52 52),Z1925,Z1925⟩,Z3211,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5374,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z7073,Z1088,Z1088⟩,(R Z2213 u44 44),Z3653⟩,⟨⟨(R u71 Z363 71),Z5795,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z7407 u44 44) u82 82),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3874⟩,⟨⟨Z599,Z6756,Z599,Z599⟩,⟨Z1744,(R Z7659 u119 119),Z1744,Z1744⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R Z4688 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z6897 u44 44),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),Z3341,(R (R Z4935 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5426,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z7169 u44 44) u119 119),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2289 u100 100) u124 124),Z3716⟩,⟨⟨(R u65 Z422 65),(R (R Z5848 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1499 u125 125),Z7462,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),(R Z3984 u76 76)⟩,⟨⟨Z652,(R Z6794 u82 82),Z652,Z652⟩,⟨Z1808,(R Z7727 u44 44),Z1808,Z1808⟩,Z2888,(R Z4789 u76 76)⟩,⟨⟨Z945,Z6923,Z945,Z945⟩,Z2030,Z3415,(R (R Z5034 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5176 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z984 28),Z6985,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u57 Z2086 57),Z3500⟩,⟨⟨(R u7 Z304 7),(R (R Z5564 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1233 u96 96),Z7278,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2402,Z3780⟩,⟨⟨Z485,Z6257,Z485,Z485⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7513 u82 82),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2632,(R (R Z4114 u60 60) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1900,(R (R Z7793 u44 44) u119 119),Z1900,Z1900⟩,(R u121 Z2963 121),(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5296 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1062,Z7037,Z1062,Z1062⟩,(R (R Z2162 u44 44) u46 46),Z3596⟩,⟨⟨Z334,(R (R Z5748 u60 60) u124 124),Z334,Z334⟩,⟨(R u94 Z1320 94),(R Z7339 u44 44),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2439,Z3828⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z6720,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u65 Z1698 65),(R Z7587 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2705,Z4368⟩,⟨⟨(R u32 Z775 32),Z6884,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7838 u44 44) u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4892 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5388 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z7091 u44 44) u82 82),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,Z2220,Z3665⟩,⟨⟨(R u71 Z367 71),(R (R Z5812 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7430 u44 44),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2498,Z3878⟩,⟨⟨Z615,(R Z6762 u52 52),Z615,Z615⟩,⟨Z1757,(R (R Z7683 u44 44) u52 52),Z1757,Z1757⟩,(R (R Z2771 u119 119) u125 125),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R Z859 u82 82),Z6901,(R Z859 u82 82),(R Z859 u82 82)⟩,(R u7 Z1990 7),Z3355,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5472,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z7194,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3733⟩,⟨⟨(R u65 Z430 65),(R (R Z5858 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7469,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u121 Z2548 121),(R Z3996 u76 76)⟩,⟨⟨Z663,(R (R Z6802 u44 44) u82 82),Z663,Z663⟩,⟨(R Z1816 u100 100),Z7770,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2923,(R (R (R Z4797 u60 60) u76 76) u124 124)⟩,⟨⟨Z958,Z6933,Z958,Z958⟩,(R u36 Z2047 36),Z3427,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5190 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,Z7002,Z1006,Z1006⟩,(R u121 Z2115 121),Z3506⟩,⟨⟨(R u7 Z315 7),(R (R Z5579 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z7293 u82 82),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2408,Z3787⟩,⟨⟨(R Z489 u76 76),(R Z6341 u52 52),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R Z7520 u52 52) u82 82),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2638 u52 52),Z4244⟩,⟨⟨(R u7 Z722 7),(R Z6855 u119 119),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1908,(R Z7801 u52 52),Z1908,Z1908⟩,(R u62 (R u57 Z2972 57) 62),(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5310 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z7055,Z1072,Z1072⟩,Z2177,Z3617⟩,⟨⟨(R u7 Z339 7),(R (R Z5766 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1347 28),(R Z7366 u44 44),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2450 u79 79),Z3833⟩,⟨⟨Z547,(R Z6727 u44 44),Z547,Z547⟩,⟨(R u65 Z1704 65),(R Z7614 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2717 u100 100) u124 124),(R (R Z4416 u60 60) u124 124)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z6888,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1957,(R (R (R Z7851 u44 44) u52 52) u119 119),Z1957,Z1957⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z4903 u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z5401 u60 60) u124 124),Z162,Z162⟩,⟨(R u7 Z1137 7),Z7137,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2228,Z3675⟩,⟨⟨Z386,(R (R Z5826 u60 60) u124 124),Z386,Z386⟩,⟨Z1447,(R Z7443 u119 119),Z1447,Z1447⟩,(R Z2505 u128 128),Z3882⟩,⟨⟨Z632,Z6784,Z632,Z632⟩,⟨(R Z1761 u100 100),(R Z7701 u44 44),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2831,(R Z4737 u76 76)⟩,⟨⟨Z888,Z6909,Z888,Z888⟩,(R u7 Z1996 7),Z3378,Z4969⟩⟩,⟨⟨⟨Z267,(R (R Z5497 u60 60) u124 124),Z267,Z267⟩,⟨(R u32 Z1197 32),(R Z7203 u82 82),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2316 u46 46) u61 61),Z3739⟩,⟨⟨Z441,(R (R Z5866 u60 60) u124 124),Z441,Z441⟩,⟨Z1553,(R Z7479 u44 44),Z1553,Z1553⟩,Z2560,(R Z4024 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6814 u44 44),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1825 36),(R Z7775 u119 119),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z4811 u60 60) u76 76) u124 124)⟩,⟨⟨Z967,Z6938,Z967,Z967⟩,Z2064,Z3446,(R (R Z5054 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24389 ok24389)
