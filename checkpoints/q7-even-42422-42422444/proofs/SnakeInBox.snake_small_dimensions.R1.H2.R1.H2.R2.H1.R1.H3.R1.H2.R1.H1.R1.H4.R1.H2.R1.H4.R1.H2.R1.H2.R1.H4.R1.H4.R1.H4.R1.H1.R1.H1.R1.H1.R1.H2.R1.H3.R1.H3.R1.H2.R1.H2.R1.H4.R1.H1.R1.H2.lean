import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s35602 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 6494019616045590200356) (lf 90117)) (node (lf 94569074278532) (lf 1143997876692008984) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 8412670170690432434248) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 134702523875376) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803498022609028) (lf 1035922481624170540) (lf 1071967769371410506) (lf 900803498022609028)) (node (lf 8707709976289488437388) (lf 1008900880973905964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 630578721601978376) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 9329000512) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1144014369366474806) (lf 34638576050203) (lf 34638576050203)) (node (lf 761941) (lf 1103512759717183496) (lf 761941) (lf 761941)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 221205) (lf 1144034161448697946) (lf 221205) (lf 221205)) (node (lf 8412670172896167502018) (lf 119853881704506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3473789) (lf 7453250308979743342630) (lf 1335431)) (node (lf 3288653861) (lf 8486403077401597247512) (lf 3288653861) (lf 3288653861)) (node (lf 1827023) (lf 8486529204579442917448) (lf 1827023) (lf 1827023)) (node (lf 1007667) (lf 138001461477438) (lf 1007667) (lf 1007667))) (node (node (lf 81000834017446539126980612) (lf 1035927979182309430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 1745097) (lf 9372063002007264231514) (lf 1745097) (lf 1745097)) (node (lf 2105565) (lf 7231799291609604079624) (lf 2105565) (lf 2105565))) (node (node (lf 116558232961156) (lf 1035937874518523976) (lf 116558232961156) (lf 116558232961156)) (node (lf 96114251527134608588390430) (lf 954863183674900534) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357382577569822) (lf 1130511268005314572) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326235) (lf 6051198665889813790732) (lf 3326235) (lf 3326235))) (node (node (lf 6375596055) (lf 125351439925259) (lf 6375596055) (lf 6375596055)) (node (lf 8486430125394151096454) (lf 1144050653250650170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 1130496975964553252) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277139) (lf 7231916391796985692180) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 83567178874887) (lf 909818391173873702) (lf 4630618117)) (node (lf 58827831861283) (lf 954846691000483864) (lf 58827831861283) (lf 58827831861283)) (node (lf 1843401) (lf 9371900864724097204300) (lf 1843401) (lf 1843401)) (node (lf 2056371) (lf 1103490773510832196) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 125351036928011) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 8412724198492798189612) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101141145) (lf 1144040757645885542) (lf 15101141145) (lf 15101141145)) (node (lf 14093884496544902398014) (lf 828752500516749320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 1035940073810214988) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570650179) (lf 109955995140154) (lf 5570650179) (lf 5570650179)) (node (lf 193520556818524) (lf 134702523645972) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375405) (lf 6272586616372495335436) (lf 3375405) (lf 3375405))) (node (node (lf 794641) (lf 136348770959466) (lf 794641) (lf 794641)) (node (lf 1663051) (lf 1026937269984591936) (lf 1663051) (lf 1663051)) (node (lf 59930565173323) (lf 1103512761596231716) (lf 59930565173323) (lf 59930565173323)) (node (lf 3244383) (lf 7010456384819777716246) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 1026904284635267083) (lf 1071961177267748926) (lf 73735)) (node (lf 11068532859376786292772) (lf 9371972893730832941080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 1144026463994724428) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 134705073422430) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 116557292929088) (lf 1187977) (lf 1187977)) (node (lf 105015642742935) (lf 981884780365168694) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 1103478674856214536) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293443) (lf 7010528434717234380808) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1117009265149542484) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042054213) (lf 1117002666804314170) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971941) (lf 134702523662358) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 792710507210866700) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 7822239225953552613400) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 1117018059967332416) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315497005) (lf 1130525563401519142) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 828753601236353050) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 7010555471708161441828) (lf 548875)) (node (lf 125355869642884) (lf 981868287690801176) (lf 125355869642884) (lf 125355869642884)) (node (lf 15906480269) (lf 9371900862525073948744) (lf 15906480269) (lf 15906480269)) (node (lf 1958125) (lf 1103489672657010736) (lf 1958125) (lf 1958125))) (node (node (lf 352267) (lf 100064886734902) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 918828887084367916) (lf 7449485359) (lf 7449485359)) (node (lf 1827015) (lf 8412724223781565628506) (lf 1827015) (lf 1827015)) (node (lf 1007675) (lf 828743704423596040) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 136348770959424) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 8412616117599299239990) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 1103464381473275916) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 855758702970912776) (lf 3293455) (lf 3293455))) (node (node (lf 172045) (lf 1035951066443415563) (lf 172045) (lf 172045)) (node (lf 8412670172895966150788) (lf 1035951066443415610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 138001058578458) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 7453178241490100633620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3383707) (lf 855785095410728998) (lf 1597579)) (node (lf 7046832167) (lf 7822338305145354944536) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 1035937872572366920) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 138002266783818) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 918813498284261508) (lf 4295442439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 483379) (lf 8265060173910305767468) (lf 483379) (lf 483379)) (node (lf 2040033) (lf 9371972933313251541088) (lf 2040033) (lf 2040033)) (node (lf 2007229) (lf 675614717875765256) (lf 2007229) (lf 2007229))) (node (node (lf 30238650343447) (lf 109960491778120) (lf 30238650343447) (lf 30238650343447)) (node (lf 17047216310) (lf 8412697182392592056374) (lf 17047216310) (lf 17047216310)) (node (lf 15101321375) (lf 134699570495500) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 828743704692031500) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1144039658134208519) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 1026930672914726976) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 101166076616740) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 999900282278887444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 900803497418096664) (lf 891813892698193962) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 8412697165899917639704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008919579920498832) (lf 9150566957436944203852) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 9224480056518695862450) (lf 134703328591940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927828394321723526) (lf 7114014727) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512784544503578662) (lf 9371954890327439704108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1130480481410842632) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 6272640657369000624136) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 1144026464867303500) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 123151745286202) (lf 14161584323) (lf 14161584323)) (node (lf 2105569) (lf 1103489670777962516) (lf 2105569) (lf 2105569)) (node (lf 3506477) (lf 7453178237092054122508) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207314849808) (lf 774702703086764056) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 58829979623499) (lf 1144030862041055296) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1103478676869480486) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 83569997447179) (lf 1071965575314260038) (lf 1122439)) (node (lf 97318390292621) (lf 1143997876692402200) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 981901274113589332) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 138004682096744) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 119852807749643) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 100062672142390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1103486371437723656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 8191120055436793167880) (lf 3416479) (lf 3416479))) (node (node (lf 828746454143238280) (lf 1008926172627337306) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 112713432342723) (lf 1008918473160097850) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134568226422340206628) (lf 1103489670912180246) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440955) (lf 1071957875780075532) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 819738702179123224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458688525) (lf 139646433312832) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676941) (lf 1130534359494672422) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 855785094605422618) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 855785095276511268) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 83569997774872) (lf 6912598055) (lf 6912598055)) (node (lf 5302214727) (lf 981894677043822664) (lf 5302214727) (lf 5302214727)) (node (lf 2105521) (lf 1130514568956166192) (lf 2105521) (lf 2105521))) (node (node (lf 1400971) (lf 900819990092513334) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1026915279751872556) (lf 4228243495) (lf 4228243495)) (node (lf 1630359) (lf 9371954915616207143002) (lf 1630359) (lf 1630359)) (node (lf 1007709) (lf 7453151213295266594824) (lf 1007709) (lf 1007709))) (node (node (lf 172037) (lf 139647305891904) (lf 172037) (lf 172037)) (node (lf 35738356244535) (lf 9371846809433940754486) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008927827197329612) (lf 1103472078054785036) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3227927) (lf 8781532959386884407304) (lf 3227927) (lf 3227927))) (node (node (lf 253979) (lf 1117015861950873696) (lf 253979) (lf 253979)) (node (lf 12027628456416746422278) (lf 1035953265466703930) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143526567) (lf 1130512368456482842) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 738671709728833556) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 999900283486847014) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 8486421091800106762264) (lf 7046733833) (lf 7046733833)) (node (lf 1695949) (lf 1144024264971468872) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 138004682702958) (lf 2007251) (lf 2007251))) (node (node (lf 385041) (lf 109960491499578) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 9150503889449974857772) (lf 12282388627) (lf 12282388627)) (node (lf 2039961) (lf 1117015860944126048) (lf 2039961) (lf 2039961)) (node (lf 9445858999802391134396) (lf 6493947543058389352456) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10256632915856673923078) (lf 1144024265844047944) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362592305) (lf 9150593966940080570422) (lf 4362592305) (lf 4362592305)) (node (lf 17114587355) (lf 1130485979774369812) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 7453151215494289850380) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459926) (lf 126453166194790) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 1144024264971190336) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032807) (lf 1130511269615927332) (lf 8121032807) (lf 8121032807)) (node (lf 3359067) (lf 7305793440084505690132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 954846693215076376) (lf 855785096081817648) (lf 10000375941)) (node (lf 11476942986) (lf 8412724187497681911832) (lf 11476942986) (lf 11476942986)) (node (lf 6107586627) (lf 9150593979034708475980) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 134703462809670) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 136348770959418) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1035922479409578028) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 1130485978969063432) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 7231871349203642138632) (lf 2105593) (lf 2105593))) (node (node (lf 1677893641) (lf 1008922874092453972) (lf 1677893641) (lf 1677893641)) (node (lf 15235342531) (lf 139646432968762) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 134700107366420) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 6494001588452941152268) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 8264916047727113371672) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1144034160575987776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 138001058676774) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375461) (lf 101165136936982) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 1143997877296545816) (lf 8191246189211708604484) (lf 1122313)) (node (lf 103915728511117) (lf 7379517379178834346028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531270608053633044) (lf 8486511196778003169364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023607) (lf 6124949611188743929864) (lf 2023607) (lf 2023607))) (node (node (lf 3422773267) (lf 123151745286155) (lf 3422773267) (lf 3422773267)) (node (lf 12416630936) (lf 918834384642506806) (lf 12416630936) (lf 12416630936)) (node (lf 6510321755) (lf 1103490769484300296) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 7305703361494888349704) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 1035947767908483083) (lf 6107389979) (lf 6107389979)) (node (lf 125908377182403) (lf 981901273039798330) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 1130525562327777302) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211583) (lf 1071933684510949388) (lf 3211583) (lf 3211583))) (node (node (lf 6778298403) (lf 918817891968040984) (lf 6778298403) (lf 6778298403)) (node (lf 12249124504285601153092) (lf 8265060189303468556360) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438324327) (lf 1130507971483648042) (lf 69826438324327) (lf 69826438324327)) (node (lf 3211631) (lf 7453340374375221149722) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 101166076461092) (lf 1335429)) (node (lf 100066766635142) (lf 7822320290746845429784) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449731143) (lf 8486511190180933402696) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 96765278486576) (lf 974931) (lf 974931))) (node (node (lf 3020038157) (lf 981884783653765174) (lf 3020038157) (lf 3020038157)) (node (lf 4362477615) (lf 7822320301741961707564) (lf 4362477615) (lf 4362477615)) (node (lf 16577716423) (lf 1035947768177016922) (lf 16577716423) (lf 16577716423)) (node (lf 2056429) (lf 6124994647185017716744) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 981894679258415176) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705591) (lf 9371864823832450269238) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 1130500272888872972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490073) (lf 999873891047030792) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 1144037459110920203) (lf 2080595991) (lf 2080595991)) (node (lf 113812943986883) (lf 126450951569466) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143297191) (lf 1130534358689366042) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 7305658332095684329492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 136348770959367) (lf 7305793449980110340134) (lf 2483101701)) (node (lf 1333122667527831560) (lf 8043735262827291246616) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15101173961) (lf 8412670172889455689804) (lf 15101173961) (lf 15101173961)) (node (lf 2023635) (lf 1130525565012131902) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 119852807700491) (lf 1187975) (lf 1187975)) (node (lf 169328146415636) (lf 954857686116761644) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711852233) (lf 9150621013826612281444) (lf 16711852233) (lf 16711852233)) (node (lf 69826975096895) (lf 7453178234893030866952) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10268893331) (lf 1008918475777507404) (lf 10268893331) (lf 10268893331)) (node (lf 5033730115) (lf 1035927976967716918) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 1130494775867523092) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 5682272791614206427148) (lf 3244331) (lf 3244331))) (node (node (lf 204817) (lf 1144040757645852683) (lf 204817) (lf 204817)) (node (lf 1646789) (lf 112157300195392) (lf 1646789) (lf 1646789)) (node (lf 7047258185) (lf 1130514568150859812) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 891794097059708948) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 891809490222497840) (lf 13221666949)) (node (lf 59926672416811) (lf 9371954879332323426328) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916739) (lf 9371972922318135263308) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 109960223064128) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 100059853570102) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 1103473177297993736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 747672311913824264) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 1035944469373550603) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 1008916274136809530) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 747674510937079820) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 819738698957897752) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1117015860944044096) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742797) (lf 1103490771497566246) (lf 7315742797) (lf 7315742797)) (node (lf 3506533) (lf 882787997316579350) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7379382255801213173892) (lf 981879286095626284) (lf 909835983359918150) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 900814488306401324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117112149942421) (lf 1026937270387376212) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 7231754255613330292744) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013707411) (lf 126452897726528) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 1026920777310011446) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321749) (lf 1103503963624030216) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 891813890416492552) (lf 3260681) (lf 3260681))) (node (node (lf 86871821664394) (lf 119856096428122) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377247941) (lf 1117009263874179130) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 1130534358420930582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 7453160227091591118868) (lf 3375425) (lf 3375425))) (node (node (lf 6778363941) (lf 1026904284635545624) (lf 6778363941) (lf 6778363941)) (node (lf 13758980293) (lf 9150503904843137646664) (lf 13758980293) (lf 13758980293)) (node (lf 69826438291503) (lf 1130525563669954602) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309935) (lf 8191264180520473935898) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 828755800930730020) (lf 548869)) (node (lf 125355869642914) (lf 900803493190172696) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738501) (lf 8486457146985404858440) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 138001058758704) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 94565114003500) (lf 3288719403) (lf 3288719403)) (node (lf 1827027) (lf 1117009263874359380) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 5682263782215928414216) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 136347495432199) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 7527172402059630149686) (lf 32439015923739) (lf 32439015923739)) (node (lf 761933) (lf 1130534357481406472) (lf 761933) (lf 761933)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 221197) (lf 1026943869403299936) (lf 221197) (lf 221197)) (node (lf 7822338331541218279556) (lf 1117012562409111610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 1103478676064174106) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 828747003763834900) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3506557) (lf 828759099599880230) (lf 1597575)) (node (lf 2617548809) (lf 900803495471939608) (lf 2617548809) (lf 2617548809)) (node (lf 1958095) (lf 1026930673317609544) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 134703329247300) (lf 811091) (lf 811091))) (node (node (lf 95117487743109) (lf 100064887128118) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879678096) (lf 9150485875051465343020) (lf 11879678096) (lf 11879678096)) (node (lf 2040021) (lf 8486529217773582450784) (lf 2040021) (lf 2040021)) (node (lf 2105533) (lf 7305586267904576503816) (lf 2105533) (lf 2105533))) (node (node (lf 116558434312324) (lf 1035937874786959432) (lf 116558434312324) (lf 116558434312324)) (node (lf 96114251522628260181950494) (lf 9150539923744552026166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 1130512367516958732) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 6124985642184786214924) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 125353654567012) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 954873077803057216) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 1103478676735262756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342675) (lf 792714905257377812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 83571943931928) (lf 8781559997477323096102) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9150539907251877609496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101141137) (lf 8265123241897275113548) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 1130512371275055172) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 125353654517818) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 8486511174787770613804) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950489) (lf 1144050653250650218) (lf 16711950489) (lf 16711950489)) (node (lf 140203773386943) (lf 7010501413119470108680) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282159251) (lf 112159515033676) (lf 12282159251) (lf 12282159251)) (node (lf 6644392003) (lf 112155286831162) (lf 6644392003) (lf 6644392003)) (node (lf 15101321437) (lf 101165002874900) (lf 15101321437) (lf 15101321437)) (node (lf 3391789) (lf 828747003226963980) (lf 3391789) (lf 3391789))) (node (node (lf 794689) (lf 139647305891946) (lf 794689) (lf 794689)) (node (lf 50033081294923) (lf 1035944469373550656) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930564976683) (lf 1130534359360454692) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 8191048005539336503318) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1026904287253135384) (lf 891820490707484740) (lf 188423)) (node (lf 11068532857727317475340) (lf 1035911484293300248) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 9372062994310682837068) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 138003608305758) (lf 2040055) (lf 2040055))) (node (node (lf 1450129) (lf 116553870213131) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1008906378532044854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1130500272620437512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7231889363602151653384) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1144030862041055243) (lf 10268876937) (lf 10268876937)) (node (lf 55531042086981) (lf 1144024264971190330) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 138001058545686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 855785093665898508) (lf 3522871) (lf 3522871))) (node (node (lf 15235080355) (lf 8264961083723387158552) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1144039658134208576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941733) (lf 134701315325990) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 7305658335394219212826) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 7305703376888051138596) (lf 286739)) (node (lf 1368103) (lf 1008889885857677336) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 8265123239698251857992) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936113) (lf 1130511270421233712) (lf 17248936113) (lf 17248936113))) (node (node (lf 614411) (lf 100064618348598) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 954857684640202796) (lf 3154468903) (lf 3154468903)) (node (lf 2023647) (lf 8486511200076538052698) (lf 2023647) (lf 2023647)) (node (lf 2089211) (lf 7010429355525432049672) (lf 2089211) (lf 2089211))) (node (node (lf 172051) (lf 139646432968711) (lf 172051) (lf 172051)) (node (lf 11585104749883086422042) (lf 8486403093894271664182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 1130485979237498892) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 8781505937789120135176) (lf 3326223) (lf 3326223))) (node (node (lf 761877) (lf 123154362876000) (lf 761877) (lf 761877)) (node (lf 8412670172896167501956) (lf 123152416636986) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 693635713455046676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3408255) (lf 882806693175001126) (lf 1335443)) (node (lf 7046750217) (lf 8043699234030272217112) (lf 7046750217) (lf 7046750217)) (node (lf 14966972615) (lf 9150620998433449492552) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 138003608961118) (lf 2023669) (lf 2023669))) (node (node (lf 7527046280383705464964) (lf 4295442443) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417811) (lf 8412634126500250615852) (lf 417811) (lf 417811)) (node (lf 1843353) (lf 1035951066711900256) (lf 1843353) (lf 1843353)) (node (lf 1941725) (lf 6051225685288554807304) (lf 1941725) (lf 1941725))) (node (node (lf 84022336846697872777953286) (lf 1117002667811340360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17047216286) (lf 8486484158687564480566) (lf 17047216286) (lf 17047216286)) (node (lf 140202833862863) (lf 137998105378828) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 7010429357724455305228) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 1144039658134208523) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1035937872303685696) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498697) (lf 1103486373316771876) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 101165002719252) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 900803497686532120) (lf 101166479114282) (lf 10000343173)) (node (lf 94569476931722) (lf 981868288764755992) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1130534361507938372) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 7114014731) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1026915280154820652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 1103463281693196296) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067257) (lf 6494001586253917896712) (lf 17249067257) (lf 17249067257))) (node (node (lf 1677910037) (lf 981901276328181844) (lf 1677910037) (lf 1677910037)) (node (lf 15235326147) (lf 125351036977210) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130512368053829652) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 6493992581253686394892) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 7379472332187444281368) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1008926169741606976) (lf 58829979639883) (lf 58829979639883)) (node (lf 58830516477995) (lf 1130500274633703462) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 855785094336987158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 83572212711448) (lf 111063023288394) (lf 1237127)) (node (lf 95119232770189) (lf 9372062965723380514840) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 9150566961834990714964) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783927) (lf 5460866824533992112136) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570207763) (lf 119856096297024) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1116992771199549494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1130507969201946632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 828759097586614280) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 1026932871938015290) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134550210374361710628) (lf 1130512368188047382) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473723) (lf 882782499758440460) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 1144050653250650176) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 1103478677137915946) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 891813891624452122) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 882806693040783396) (lf 1106053)) (node (lf 6912663591) (lf 1116976278525181976) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 9150566955237920948296) (lf 6375989323) (lf 6375989323)) (node (lf 140753462198448) (lf 1103503966308384816) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1663115) (lf 900819990360948790) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 94565114052652) (lf 7449468967) (lf 7449468967)) (node (lf 2023575) (lf 1026940568922259546) (lf 2023575) (lf 2023575)) (node (lf 893021) (lf 8191020976244990836744) (lf 893021) (lf 893021))) (node (node (lf 696341) (lf 954873081225707592) (lf 696341) (lf 696341)) (node (lf 69823350956091) (lf 8043699250522946633782) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1103473177566429196) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7453376393276635529224) (lf 3277079) (lf 3277079))) (node (node (lf 253975) (lf 1117015860944044043) (lf 253975) (lf 253975)) (node (lf 98531217785703672605851654) (lf 125351439925306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 1130514567479771162) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 6272640663966070390804) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 101166210678822) (lf 1089541)) (node (lf 7046832137) (lf 918817893981454360) (lf 7046832137) (lf 7046832137)) (node (lf 15101190345) (lf 9372062992111659581512) (lf 15101190345) (lf 15101190345)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 112159514787898) (lf 647215) (lf 647215)) (node (lf 100067571941522) (lf 9371864818334892130348) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101239497) (lf 1144037459111002208) (lf 15101239497) (lf 15101239497)) (node (lf 2089087) (lf 828747002958528520) (lf 2089087) (lf 2089087))) (node (node (lf 10256632915856606773254) (lf 954875276826345483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 1130488178797658132) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 8191020978444014092300) (lf 3457321) (lf 3457321))) (node (node (lf 253977) (lf 1117019160485757030) (lf 253977) (lf 253977)) (node (lf 1646791) (lf 954875276826345536) (lf 1646791) (lf 1646791)) (node (lf 7047274569) (lf 1103490771363348516) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 882786897804951572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 981868290710913048) (lf 101166881767472) (lf 11074117765)) (node (lf 1417261) (lf 8486511163792654336024) (lf 1417261) (lf 1417261)) (node (lf 12470404363979179180050) (lf 9371954907919625748556) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523817079) (lf 138001997692998) (lf 8523817079) (lf 8523817079))) (node (node (lf 139273) (lf 139647037456442) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 1130488177992351752) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 7305658325498614562824) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261021641035644936) (lf 1026937269984591883) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 918844280247222330) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1130534358286712852) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 828753600296828940) (lf 3391797) (lf 3391797))) (node (node (lf 3422904355) (lf 8412490000317058220056) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 1026943867054456896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176132714901618730) (lf 1130507971215212582) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391845) (lf 1071957876451164182) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899151881) (lf 94562295316491) (lf 909834883848290372) (lf 4899151881)) (node (lf 103915460010125) (lf 8412535047308448284716) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200348022960848916) (lf 1008922871877861460) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 123154631229504) (lf 5570256915) (lf 5570256915)) (node (lf 16644513974) (lf 954863182198341686) (lf 16644513974) (lf 16644513974)) (node (lf 6241869909) (lf 1130512367248523272) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 792708308187611144) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1035947770391609434) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1008922871206674490) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260036) (lf 134700241584150) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 5682272796012252938260) (lf 3244351) (lf 3244351))) (node (node (lf 368677) (lf 954846689523875864) (lf 368677) (lf 368677)) (node (lf 12249124504285601153036) (lf 8412634141893413404744) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076833871) (lf 1130511270018580522) (lf 61030076833871) (lf 61030076833871)) (node (lf 3244399) (lf 8191210137324945391642) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1071957877390688292) (lf 1597573)) (node (lf 126455045701766) (lf 8043681219631762702360) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 1008916274808094792) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 138000521297968) (lf 974899) (lf 974899))) (node (node (lf 5167521805) (lf 1008906381149601846) (lf 5167521805) (lf 5167521805)) (node (lf 4362477613) (lf 8043681230626878980140) (lf 4362477613) (lf 4362477613)) (node (lf 14966907031) (lf 9371981937213971415130) (lf 14966907031) (lf 14966907031)) (node (lf 2056413) (lf 6272568599774962565128) (lf 2056413) (lf 2056413))) (node (node (lf 954846693886673028) (lf 1008916276754251848) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705583) (lf 8043735279319965663286) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756454942) (lf 134702523580428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 1071931485487693832) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1144037459983581280) (lf 4228112411) (lf 4228112411)) (node (lf 15503794375) (lf 1144040757645852730) (lf 15503794375) (lf 15503794375)) (node (lf 135805189808295) (lf 1103473179177041956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440973) (lf 747678908983590932) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 774702701744422923) (lf 882796793409601574) (lf 4630585349)) (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 1679561) (lf 8486457149184428113996) (lf 1679561) (lf 1679561)) (node (lf 2023603) (lf 134702925938750) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 119856096297018) (lf 1302673) (lf 1302673)) (node (lf 20669825044) (lf 9150539918246993887276) (lf 20669825044) (lf 20669825044)) (node (lf 14295834777) (lf 1117018059967381604) (lf 14295834777) (lf 14295834777)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985504407) (lf 1008918473160097803) (lf 100615985504407) (lf 100615985504407)) (node (lf 5570601027) (lf 9371981917422762115126) (lf 5570601027) (lf 5570601027)) (node (lf 17114587295) (lf 1130496974890811412) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 828744804203675660) (lf 3260715) (lf 3260715))) (node (node (lf 532505) (lf 1144040758518464614) (lf 532505) (lf 532505)) (node (lf 13490495625) (lf 1117004865827602496) (lf 13490495625) (lf 13490495625)) (node (lf 8121032777) (lf 1130525563267301412) (lf 8121032777) (lf 8121032777)) (node (lf 3539291) (lf 909808495569223700) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 1008889885857349643) (lf 1071953475720249392) (lf 13221798021)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1035940071595622476) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 134703731245130) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 109960491499584) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 900819985864540214) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 1130494775062216712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 8781397851398063046664) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 1035944471856726100) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412128323) (lf 1026930672914726970) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 8191120057635816423436) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 819738699360550936) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1144037459110920256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742765) (lf 1130512369261789222) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 891795196571336726) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 1008900883591462956) (lf 8781560015069509140550) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 918828887084318764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832804037) (lf 9150611997831264501844) (lf 14832804037) (lf 14832804037)) (node (lf 25233924200) (lf 7305541231908302716936) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161191059) (lf 126450682822667) (lf 14161191059) (lf 14161191059)) (node (lf 16644513944) (lf 1035927976698970166) (lf 16644513944) (lf 16644513944)) (node (lf 6510321741) (lf 1130525561388253192) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 909828288926007304) (lf 3178765) (lf 3178765))) (node (node (lf 119857371897994) (lf 1117012563684425818) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289221) (lf 1144030862041055290) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 1103472078994309146) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408193) (lf 675621314945531924) (lf 3408193) (lf 3408193))) (node (node (lf 6778298373) (lf 1035911484024504344) (lf 6778298373) (lf 6778298373)) (node (lf 14832738507) (lf 9371864833728054919240) (lf 14832738507) (lf 14832738507)) (node (lf 13503516619794991923246) (lf 134701583761450) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342703) (lf 6494001601647080685604) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 765702103586127908) (lf 155659)) (node (lf 125355399856260) (lf 918817891968090136) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758931085) (lf 954873079279550536) (lf 13758931085) (lf 13758931085)) (node (lf 17114718415) (lf 1103486374122078256) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 1728711) (lf 1144030862041235540) (lf 1728711) (lf 1728711)) (node (lf 1007723) (lf 6124985639985762959368) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 136348502523968) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 7822320307239519846454) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305051) (lf 1103463281961631756) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 7453340364479616499720) (lf 3244303) (lf 3244303))) (node (node (lf 761883) (lf 1026943867054456843) (lf 761883) (lf 761883)) (node (lf 8412634141899923931268) (lf 1144034160575987770) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 1130500273828397082) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 7010456383720266088468) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3539325) (lf 7010555472807673069606) (lf 1204363)) (node (lf 7046750245) (lf 9150485864056349065240) (lf 7046750245) (lf 7046750245)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 134703463465030) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 1116992772475125814) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 9371846803936382615596) (lf 1466419) (lf 1466419)) (node (lf 1745049) (lf 1026943867457142880) (lf 1745049) (lf 1745049)) (node (lf 2007277) (lf 7453160220494521352200) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 109958276907015) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 9371900852629469298742) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 1130514566540247052) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 6272559594774731063308) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 981894675969933376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 1130500274499485732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375445) (lf 855785094202769428) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 83567178874891) (lf 7453277332776530870314) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9371900836136794882072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646737) (lf 8412697194487219961932) (lf 1646737) (lf 1646737)) (node (lf 1859763) (lf 1130514570298343492) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 126450682773515) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 1008900881645305900) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711753881) (lf 16442679400) (lf 16711753881) (lf 16711753881)) (node (lf 9445881521099734106334) (lf 7453223270889304653832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282224791) (lf 1117004865827602443) (lf 12282224791) (lf 12282224791)) (node (lf 13356277955) (lf 116553870213178) (lf 13356277955) (lf 13356277955)) (node (lf 1843423) (lf 138001058529300) (lf 1843423) (lf 1843423)) (node (lf 3440941) (lf 7010456379322219577356) (lf 3440941) (lf 3440941))) (node (node (lf 4362280977) (lf 1144050654123114616) (lf 4362280977) (lf 4362280977)) (node (lf 58829174317131) (lf 116555346772032) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076801099) (lf 1103475378334548006) (lf 61030076801099) (lf 61030076801099)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1035911486239457304) (lf 107764488405060) (lf 319495)) (node (lf 11068532859376786243596) (lf 9150620972045170425880) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 116557561364544) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1026920777309962294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 134702523547656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 7305676339897124077576) (lf 3326211) (lf 3326211))) (node (node (lf 12416393365) (lf 1008926172358901850) (lf 12416393365) (lf 12416393365)) (node (lf 97926090784102505085681668) (lf 954875276826345530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 1103486372377247766) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359035) (lf 999900281742016524) (lf 3359035) (lf 3359035))) (node (node (lf 12013887651) (lf 8412535036313332006936) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 1117019159478976576) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 137999850209318) (lf 1941709) (lf 1941709)) (node (lf 3391851) (lf 7453232287984164061210) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 7453277329477995986980) (lf 548883)) (node (lf 3691307043) (lf 1026904284635594776) (lf 3691307043) (lf 3691307043)) (node (lf 8707854107422429315212) (lf 8412697192288196706376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958065) (lf 1103490772168654896) (lf 1958065) (lf 1958065))) (node (node (lf 1155211) (lf 100059853537291) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 981879282807078956) (lf 4228243499) (lf 4228243499)) (node (lf 1826967) (lf 1008926170412744794) (lf 1826967) (lf 1826967)) (node (lf 2056411) (lf 7231790284410349322248) (lf 2056411) (lf 2056411))) (node (node (lf 204821) (lf 139647037456448) (lf 204821) (lf 204821)) (node (lf 1548460) (lf 900819988146356278) (lf 1548460) (lf 1548460)) (node (lf 15101305037) (lf 1103466580496564236) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 7453367386077380771848) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873453092876) (lf 123152416636939) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1630279) (lf 1117015860944044090) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 1130511268944838682) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 6272631656766815633428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3441023) (lf 891813892429758502) (lf 1597587)) (node (lf 3288637449) (lf 8265060162915189489688) (lf 3288637449) (lf 3288637449)) (node (lf 16040714439) (lf 9371981927318366765128) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 16443179112) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401546) (lf 9328656442) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959873587) (lf 8486421102795223040044) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 9150621011627589025888) (lf 2040009) (lf 2040009)) (node (lf 1941693) (lf 6125012661583527231496) (lf 1941693) (lf 1941693))) (node (node (lf 10256524826167014998022) (lf 1117002668079775816) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139650796011678) (lf 9371927874227233570870) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202833862815) (lf 1130534357749841932) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 7231790286609372577804) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 1144039659006836836) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 109958276907072) (lf 13490512069) (lf 13490512069)) (node (lf 7047274597) (lf 1130507971080994852) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 1071957876316946452) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 918817896196046872) (lf 882798992432857130) (lf 11074084997)) (node (lf 11544125578) (lf 9150566928849641881624) (lf 11544125578) (lf 11544125578)) (node (lf 6107603027) (lf 8412724216084984234060) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1130514570432561222) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 9329000506) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 9150611975841031946284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278219) (lf 1130484879457419272) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105599) (lf 828753600028393480) (lf 2105599) (lf 2105599))) (node (node (lf 13745439023113) (lf 1008922873824018516) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 7114063930) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1130514567077117972) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 828752500785184780) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 7822194189957278826520) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 119853881704512) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609034) (lf 134702523793446) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490145) (lf 882806692101259286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 130854232637544) (lf 1368199)) (node (lf 103915728511141) (lf 819749694074175532) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456545771588) (lf 9371927890719907987540) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023655) (lf 5534653800828964536328) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 123151745286151) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1144014369366425654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103489669972656136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 7010555456314998652936) (lf 3514795) (lf 3514795))) (node (node (lf 3959644179) (lf 1026940571136852058) (lf 3959644179) (lf 3959644179)) (node (lf 117111747289283) (lf 112157300195386) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568224772871192612) (lf 1130514567211335702) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506491) (lf 7453376395475658784780) (lf 3506491) (lf 3506491))) (node (node (lf 303139) (lf 83567179153432) (lf 303139) (lf 303139)) (node (lf 51132458639373) (lf 7822338331533634011208) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 1130500274902138922) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 909828290133966874) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 891813892295540772) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1143997876692058136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 9371927884122838220872) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 1130525564072607792) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 954863182198259723) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1116987273641459756) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 9150612001129799385178) (lf 14967005383) (lf 14967005383)) (node (lf 208915397443676) (lf 666607518621007880) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 117108257235091) (lf 954873077803057163) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956087) (lf 8412634131997808754742) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1130494775330652172) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 8781541966586139164680) (lf 3293463) (lf 3293463))) (node (node (lf 516127) (lf 1117015862219309152) (lf 516127) (lf 516127)) (node (lf 12027736546106405347334) (lf 1117018059967332410) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 6494001592850987663380) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 1071957877524906022) (lf 872488965)) (node (lf 1333122667527847972) (lf 9150503878454858579992) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695945) (lf 8043735291414593568844) (lf 1695945) (lf 1695945)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 116553870163979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939748) (lf 8265096202707324796972) (lf 20669939748) (lf 20669939748)) (node (lf 16711950549) (lf 9372063005305799114848) (lf 16711950549) (lf 16711950549)) (node (lf 69826975227999) (lf 7010456377123196321800) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 87421443301523) (lf 954875280517398604) (lf 87421443301523) (lf 87421443301523)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 1103472078591655956) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522857) (lf 666609717644263436) (lf 3522857) (lf 3522857))) (node (node (lf 532511) (lf 1117019159478976523) (lf 532511) (lf 532511)) (node (lf 13490512009) (lf 1008918473160097856) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738633) (lf 1130512369127571492) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 7453376399873705295892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 981868287690473483) (lf 855780693203468336) (lf 13221601413)) (node (lf 26941055131685) (lf 1008889886529028120) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 1026932872340865100) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 1103512763877933126) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 139646432919563) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1144008871808679980) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1103472077786349576) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 7453232278088559411208) (lf 2105569) (lf 2105569))) (node (node (lf 84122774184073) (lf 1026937272601968724) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235375299) (lf 954873077803057210) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7231871351402665394188) (lf 3424565) (lf 3424565))) (node (node (lf 6644129827) (lf 774702705905336344) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 1035951066443415616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1103489671985922086) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 8191210135125922136086) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760533807327459983364) (lf 900814488306286599) (lf 999906876395864132) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 9150404810258172526636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456545656852) (lf 9150593983432754987092) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 206716307161192) (lf 828739306377019400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 125351036977163) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 981884780365217846) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869901) (lf 1103492968507588616) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 855785093397463048) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 119853881704455) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377215173) (lf 1026937269984591930) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260004) (lf 137998776467478) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 6493929535256949604372) (lf 3277119) (lf 3277119))) (node (node (lf 6778363941) (lf 981868287690752024) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939107644646129676) (lf 8486421118188385828936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438324303) (lf 1130512369530224682) (lf 69826438324303) (lf 69826438324303)) (node (lf 3260783) (lf 882790196339834906) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 891802893152731172) (lf 1138823)) (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695947) (lf 9150593976835685220424) (lf 1695947) (lf 1695947)) (node (lf 1007715) (lf 1130534360165761072) (lf 1007715) (lf 1007715))) (node (node (lf 5167489029) (lf 1008906378532012043) (lf 5167489029) (lf 5167489029)) (node (lf 4362477585) (lf 8265042159511796252716) (lf 4362477585) (lf 4362477585)) (node (lf 1108007568218308758) (lf 1117012562409242714) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056381) (lf 828744803935240200) (lf 2056381) (lf 2056381))) (node (node (lf 116558434312338) (lf 1026930675263766600) (lf 116558434312338) (lf 116558434312338)) (node (lf 96111964126363120197550110) (lf 8265096208204882935862) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424664121374) (lf 1130507969470382092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 5534689831825006821388) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1035953267681312868) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 136347495776314) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 1130494776941264932) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457357) (lf 8191120062033862934548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 819738698689216523) (lf 7453376409769309945894) (lf 1409392645)) (node (lf 58827831877675) (lf 8412670144302153367576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843405) (lf 954875278302806092) (lf 1843405) (lf 1843405)) (node (lf 2056419) (lf 138001460822078) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 123154362794042) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 9371900847131911159852) (lf 1499191) (lf 1499191)) (node (lf 16711852185) (lf 1144039658134257764) (lf 16711852185) (lf 16711852185)) (node (lf 14093884496544902529118) (lf 6272631650169745866760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671562903) (lf 1008918476045942860) (lf 10671562903) (lf 10671562903)) (node (lf 5033746499) (lf 1144014369366818870) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 1103478675661520916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309867) (lf 675616916899020812) (lf 3309867) (lf 3309867))) (node (node (lf 794649) (lf 136348502524010) (lf 794649) (lf 794649)) (node (lf 13490495625) (lf 981901273039798336) (lf 13490495625) (lf 13490495625)) (node (lf 61030211084363) (lf 134701181108260) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162463) (lf 999880488116797460) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7231862348606289805445) (lf 1008889888743620632) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1026904285038542872) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 9371981929517390020684) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 138002266128458) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 112159514787904) (lf 1187981) (lf 1187981)) (node (lf 105015642841239) (lf 918834384642457654) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 1103475376321282056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 10268893321) (lf 116555346771979) (lf 10268893321) (lf 10268893321)) (node (lf 46734412161093) (lf 1035937872303685690) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 765688909446594572) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 7379517368183718068248) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 1035953265466703936) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 1103492970520854566) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 6493992588950267789338) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900803497552822404) (lf 1008900880973791243) (lf 999907975907491910) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 954857684640153644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832803989) (lf 9371972926716181774420) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 7453115184498247565320) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403111059) (lf 126453166161984) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 100062672191542) (lf 34638576115755) (lf 34638576115755)) (node (lf 794717) (lf 134699302060040) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 999900281473581064) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 1144034161180262490) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840311429) (lf 1008926169741606970) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 1130493676758532122) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 6051225691885624573972) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 83569997725720) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480331) (lf 8043735289215570313288) (lf 15906480331) (lf 15906480331)) (node (lf 13503584176538449985582) (lf 138000118644778) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286731) (lf 3375481) (lf 828759099465662500) (lf 286731)) (node (lf 1026915284114751620) (lf 954846689523925016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738445) (lf 9150539933640156676168) (lf 14832738445) (lf 14832738445)) (node (lf 139654017630414) (lf 1130507971886301232) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 221195) (lf 100059450884103) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 900814488306450476) (lf 4228259887) (lf 4228259887)) (node (lf 1728663) (lf 9372062998708729348180) (lf 1728663) (lf 1728663)) (node (lf 1007707) (lf 6493920521460625080328) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 136347495432203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 8265042165009354391606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853205) (lf 1130484879725854732) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8191210127429340741640) (lf 3260687) (lf 3260687))) (node (node (lf 1812111373) (lf 1035951068658057312) (lf 1812111373) (lf 1812111373)) (node (lf 8412670170696942895236) (lf 1026943867054456890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 134702523695130) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7305604288900155785236) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3359103) (lf 792724800862027814) (lf 1335435)) (node (lf 3288653833) (lf 9371846792941266337816) (lf 3288653833) (lf 3288653833)) (node (lf 14966972619) (lf 9371972920119112007752) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 138001998348358) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 1144014370239397942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 450611) (lf 7822338316140471222316) (lf 450611) (lf 450611)) (node (lf 1843401) (lf 9150612004428334268512) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 8191029983444245594120) (lf 2007261) (lf 2007261))) (node (node (lf 30238247673875) (lf 109960223342664) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819284126) (lf 8265123229802647207990) (lf 12819284126) (lf 12819284126)) (node (lf 17114603743) (lf 1130525561656688652) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 6493920523659648335884) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1008916274136809536) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 134702523777060) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 891813891221798932) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 83572212367384) (lf 792726999885283370) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 8265123213309972791320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843345) (lf 981896876067078220) (lf 1843345) (lf 1843345)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 126453166161978) (lf 1695903) (lf 1695903)) (node (lf 65425170161687) (lf 9150593961442522431532) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867118911640) (lf 1103458883646619656) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9445881521099734106302) (lf 738665112659066888) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6715326495144419672198) (lf 1117004867103031372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624713411) (lf 119852807749690) (lf 13624713411) (lf 13624713411)) (node (lf 1843421) (lf 1130507970007253012) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 7305604284502109274124) (lf 3457325) (lf 3457325))) (node (node (lf 6510092313) (lf 774702702684110872) (lf 6510092313) (lf 6510092313)) (node (lf 50032947060803) (lf 1117009263874179136) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076801067) (lf 1130496976098770982) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342687) (lf 828752501456273430) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1035911486507892760) (lf 108864000032838) (lf 581639)) (node (lf 97318390292645) (lf 1116976278525526040) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 8412697198885266473044) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 134706147213416) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 119852807749639) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1035927976698921014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 138001058430984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 7453250292487068925960) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 1008926169741606923) (lf 12416393353) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 981896874993221690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568226422340206660) (lf 1130507970141470742) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391803) (lf 101164465848332) (lf 3391803) (lf 3391803))) (node (node (lf 15235113123) (lf 8486322012608304431128) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 136347495776320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 1103512761730449446) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 8191120065332397817882) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 792723701350400036) (lf 548899)) (node (lf 3691372583) (lf 1035911484024553496) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 8486484168583169130568) (lf 1695823) (lf 1695823)) (node (lf 1941681) (lf 1130512369932877872) (lf 1941681) (lf 1941681))) (node (node (lf 1269899) (lf 100064886784054) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1008900880973955116) (lf 7449468971) (lf 7449468971)) (node (lf 2023623) (lf 9150593986731289870426) (lf 2023623) (lf 2023623)) (node (lf 1007725) (lf 7305577260705321746440) (lf 1007725) (lf 1007725))) (node (node (lf 5704458261) (lf 139646432968715) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130488178260787212) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 882780300735184904) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 123154631311456) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 1144037459110920250) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143526599) (lf 1103490770692259866) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7231862348601457147924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3506559) (lf 909828290939273254) (lf 1597603)) (node (lf 7046832165) (lf 8412634115505134338072) (lf 7046832165) (lf 7046832165)) (node (lf 16040845519) (lf 1117002666804592712) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 16845832296) (lf 2007267) (lf 2007267))) (node (node (lf 139271) (lf 109960223064122) (lf 139271) (lf 139271)) (node (lf 12282388643) (lf 918828889097732140) (lf 12282388643) (lf 12282388643)) (node (lf 1646745) (lf 9371981940512506298464) (lf 1646745) (lf 1646745)) (node (lf 1810621) (lf 6272586614173472079880) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856673923090) (lf 1144024265575612488) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 139650796011678) (lf 8412724203990356328502) (lf 139650796011678) (lf 139650796011678)) (node (lf 14967070927) (lf 1103464382010146836) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7305577262904345001996) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 126450951569419) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1117002666804314176) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 1103489671851704356) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 855765300040679444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 954846692946640920) (lf 909820590197129258) (lf 13221568645)) (node (lf 94569476931722) (lf 9371927857734559154200) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 1008918473831350348) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253))) (node (node (lf 139277) (lf 136347495383051) (lf 139277) (lf 139277)) (node (lf 101717107957927) (lf 9371972904725949218860) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1103464381204840456) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249067233) (lf 7010510420318724866056) (lf 17249067233) (lf 17249067233))) (node (node (lf 1677910025) (lf 1008922871206674443) (lf 1677910025) (lf 1677910025)) (node (lf 14161600707) (lf 136347495432250) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 738667311682322444) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 8043555118842196099096) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1117012562409111616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261609002) (lf 101166210834470) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 1116976279800709144) (lf 882809987549134910) (lf 1630343)) (node (lf 97318390243469) (lf 819749694476828716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456545771540) (lf 8412724220483030745172) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577781943) (lf 5682227753418909384712) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 123154362794048) (lf 5570224147) (lf 5570224147)) (node (lf 136901614297241) (lf 900819985864589366) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 1130511267736879112) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 7231916385199915925512) (lf 3547567) (lf 3547567))) (node (node (lf 6107127827) (lf 1035947770123173978) (lf 6107127827) (lf 6107127827)) (node (lf 125907840311491) (lf 1117004865827602490) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568226422339960868) (lf 1103503964563554326) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522875) (lf 891789699013197836) (lf 3522875) (lf 3522875))) (node (node (lf 6778298403) (lf 900803493190123544) (lf 6778298403) (lf 6778298403)) (node (lf 59928551661581) (lf 8043699260418551283784) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 138001058709546) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 101165405372442) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 909828290805055524) (lf 1204357)) (node (lf 127005875298467) (lf 7527172385566955733016) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 8412724213885960978504) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 134701986414640) (lf 974947) (lf 974947))) (node (node (lf 24740152582149) (lf 981884780365135883) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 9371972930014716657754) (lf 14161600663) (lf 14161600663)) (node (lf 2105595) (lf 5682272789415183171592) (lf 2105595) (lf 2105595))) (node (node (lf 117108257235077) (lf 954873081494143048) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148527) (lf 9150503894947532996662) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 8191264170624869285896) (lf 3326231) (lf 3326231))) (node (node (lf 778271) (lf 1144037459715145824) (lf 778271) (lf 778271)) (node (lf 12027736546106338197510) (lf 1144039658134208570) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 137999044902938) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 828753600833699860) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 855775195645329446) (lf 1409359877)) (node (lf 1333122666856742920) (lf 9371864807339775852568) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1843407) (lf 8265096220299510841420) (lf 1843407) (lf 1843407)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 116557561364538) (lf 1187979) (lf 1187979)) (node (lf 20669939732) (lf 8412670155297269645356) (lf 20669939732) (lf 20669939732)) (node (lf 15101239449) (lf 1035953265735155812) (lf 15101239449) (lf 15101239449)) (node (lf 69826975227967) (lf 7305604282303086018568) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100615582834835) (lf 981896878281670732) (lf 100615582834835) (lf 100615582834835)) (node (lf 4765294659) (lf 9371972910223507357750) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 1130493676355878932) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 794655) (lf 1117019160754192486) (lf 794655) (lf 794655)) (node (lf 13490512009) (lf 1026932871938015296) (lf 13490512009) (lf 13490512009)) (node (lf 8121032805) (lf 1103492970386636836) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 8191246162823429537812) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074183301) (lf 981868290979348504) (lf 882802290967740464) (lf 11074183301)) (node (lf 26941055131661) (lf 9150593950447406153752) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 401425) (lf 139647305891898) (lf 401425) (lf 401425)) (node (lf 101717107859607) (lf 9372062976718496792620) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1130493675550572552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 1035944471588290644) (lf 101715094462613) (lf 101715094462613)) (node (lf 8338874188302428700867) (lf 981894675969933370) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1103472078725873686) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7305658327697637818380) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 9371720692151699734552) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 123152416636992) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1130511269750145062) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 7305793441184017317910) (lf 3457381) (lf 3457381)))) (node (node (node (lf 684626317392527492) (lf 900814492534374444) (lf 1071964470836527172) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 94562295431212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916741) (lf 9371954912317672259668) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161192) (lf 7010393326728413020168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 125353654517824) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 1008906378532094006) (lf 136351858475160) (lf 136351858475160)) (node (lf 761947) (lf 1130514566271811592) (lf 761947) (lf 761947)) (node (lf 3227913) (lf 882806691161735176) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 119853881704459) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571875973) (lf 116555346772026) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 1103512760656707606) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 827429) (lf 1008889885857628184) (lf 827429) (lf 827429)) (node (lf 12249124504285601103884) (lf 918844282260521032) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826438291535) (lf 1130514568553513002) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 7453376403172240179226) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 828755801064947750) (lf 1204359)) (node (lf 126456052375686) (lf 8412616101106624823320) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695943) (lf 9371954905720602493000) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 134702926594110) (lf 1007699) (lf 1007699))) (node (node (lf 5167751181) (lf 1035927976698888203) (lf 5167751181) (lf 5167751181)) (node (lf 11215908654132681342992) (lf 8486403088396713525292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843413) (lf 1144034160576118874) (lf 1843413) (lf 1843413)) (node (lf 2105589) (lf 7010438362724686807048) (lf 2105589) (lf 2105589))) (node (node (lf 954846693886673028) (lf 1026930672914726923) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251527134608856825886) (lf 8412670160794827784246) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357932668928030) (lf 1103489670241091596) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1035953267949748324) (lf 4228112407) (lf 4228112407)) (node (lf 15503843527) (lf 139646433312826) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846502) (lf 1103475378200330276) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490125) (lf 765693307493105684) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 83572212318232) (lf 891803992664358950) (lf 2483134469)) (node (lf 58827831894059) (lf 8486457120597125791768) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679505) (lf 9150539935839179931724) (lf 1679505) (lf 1679505)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 123154631229498) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 9371927868729675431980) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950537) (lf 1117019159479009382) (lf 16711950537) (lf 16711950537)) (node (lf 14093884496544902529086) (lf 6493992579054663139336) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282175639) (lf 1026932871938015243) (lf 12282175639) (lf 12282175639)) (node (lf 5570617411) (lf 9372062982216054931510) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 6125012663782550487052) (lf 3326251) (lf 3326251))) (node (node (lf 532497) (lf 136347495776267) (lf 532497) (lf 532497)) (node (lf 1646729) (lf 1008922871206674496) (lf 1646729) (lf 1646729)) (node (lf 61030211084331) (lf 137999715991588) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211615) (lf 1071938082557460500) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1105927) (lf 1026904286984699928) (lf 104465953521726) (lf 1105927)) (node (lf 11068262641749675245580) (lf 9150611964845915668504) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 1117004865827848268) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 1130534361910591562) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456905) (lf 116553870213127) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 954863182198292534) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1130496974085505032) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260675) (lf 828755799051681800) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 116557561544788) (lf 12416393367) (lf 12416393367)) (node (lf 55530505183301) (lf 109958276907066) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 7231916387398939181068) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 7527091320773662916632) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 125351439925312) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693613) (lf 1130514568285077542) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 7305649328194964455450) (lf 3424615) (lf 3424615)))) (node (node (node (lf 900803498022609030) (lf 1026915282369413164) (lf 1071965570348154950) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 981879282807029804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295802005) (lf 1035944469642133588) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315284664) (lf 8190984947447971807240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 7114063883) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 1116992771199598646) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 137997836943368) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 101164197412872) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 1144034160575987723) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1035947767908483130) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1130494776270176282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 6125012668180596998164) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 1116976278525132824) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 8265096218100487585864) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538181550126) (lf 1130534359763107882) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359091) (lf 747687705076613156) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p35602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x348a8dbc2b521ea19da8dac6990d2e184a8d9c753056946c66ef85871c991bf640b86fca35f1a346bf8d930b0e43046c8509b8c521a5484d87fe8de31bc436051479a46126c69347d18ad218a48a387d0a35b03748a451ab902e1cda8d4c701102a1bea8bfc08d22fd450e20e9142a34f105420c8e4c8dcf1e4405a86e70e15469638280b4a34720143c551a18e621f143c7519f80ca019c6ed519d839609428cdce0f2333161c8ca5143811a1a348a151978d16190431a82e90651465619e8396a327441c8c8c02b04a1463e34684150832463670890c11c1d46162e4833d09aa0f52104c08f041145868608e4e9c0745848b191452206380c6f7517b8e2204aa701d16d220601b434580891c060ca419582bd05c202ec0c781af034e358c8bd91850292052c03b804b1a89380e8818e02a30f012c03b5177830634628b8cd17030636028b0c06d22e2075c8bb917122da1a2c8b09141031e06bc0d581a706520af48c35189a31202d28c1d1830169462e4028710a30f02348b7917d1c06461c029806d00ee05248bdc2891ac6362403180ed01ae04ac8bd91898e2220143825187a2fa358c8c2cce700c60a2406a8d8922f6053c07691838e0e42ec095474f99ce08cc71746dd816a1c1436e871102651b8e05a8709053e1b8c3a75181a30236540d08d54a30306640ce8d70a2fb021c0448d80a2eb075c0298200a2e31a2c8b8832aa2e720543865171a2e61a7434c808d22de09e4036916d0176063c0d781ab034e45d4044828f22fa0864169917122ff0124053517d80da36946ac8d7d1b76035c20d91550292052c0a78d3719ae014403b515580c645528bdcd631c56018c20d80b4a2f301b48bbc2d3043145d6036821905a637ba8b9c01922e51c7e3fb871ea2e71a7434c808d22de09e48b080a6a2e3380c1168ce69b6336c466b83a71b6945be0ef8250a2db21e48818e30a2cb073c044840507fe392c72f8047067200428a8c57d072d440e34582d3065121e643c8dc31bd208947344879a2ca458443c826b04de014c6ff8e1d01120a0c8a080c3031e06bc0d581a71cca35e46cc912700c6035c05a91031bd2089c681807702924542881c06d03ae440c10c516b833204aa36bc6d70e1a04b28b4c06900ed45966969141034e45928b3c8170e3545960c18d98a2c71a7434c827d05024576048915ca2c31a2c889515f850245760ec8250a2b720543c35159902e1c0a43cc8791c614546076806322a144ae8958183011a34b2891c6410c6a01ac03682e9224521e634588791c3a0cac8a6c0bb054521e68a28dff10f209546e182571a5a014c046914d1a06029c88f82d322af089c6f4515581da454e05a91518e0a453e36e871102594536029808d01b2029a8a5c1a7220d452602980a6a27f1c4c3fb872ea25b1c3440a86f290f3450489f868d10f202ec0d3912ca28f20a43ff5145812209328a1c3ff07bd42ce04990b2a2831a2c195513f8d1a18fc31a81af0356069c7328d9909aa397c89ed0c1093944ee06b80b4a273012403b512f90561f9640e87e484131a3489742038406006410451378d160b5419451358d1a44ce047817aa263023c897c0fd02fd44b66cc912b8302060c6a98d2d2253014405351278d1a105c20991259cae430472f51238d16030c1975121a236370a88fc68b01760cba88ec06d2237075c10c511580d2445288cc06900f9445e23f811ea22b1a2c03d911381760caa888c6990c7a18b4026804f0af1443e8478674a21b006c885c02f0401442602783ba8de3209c378881990321a52883c68d220b023c0bf50918ca64242881c2d31c6144063458328a1ff031c19547638d9a180436346ef8dde1d8a374c3070eca1d9c37886e90ea2201c3af82b50cee089416450e1a1c21d9287ec1e103c6192287dc13f05d143e632a85af0ce943de32990e4a1af435c3b250f5901243ce40e87528dd7202c375877d066543c614b8332a1df194c33c50ed83ba00c2875c6f10ef143a632d86c0a1cf1de43aec8290eb9439634186c0a1c7209c870c8290ea142d615b87558d2a42d43aa50df8a121ac286ec5e50d61436e15382130591200e40186288f5320343d447198d16197c36346ed8dda1c6286cc7a50f6320a43d850d79052201a86ac4db0c521ed44068802a1a3434432450d3901a1d52868c02b005a1572867c541101620343e550cd8d9619fa865c65b062a0b22864c017005a0e0a863c49b092a041a862c06901be01da861c0f9023142b61a690aca183024c212834d07c542fe08c802b040942f63c690bb8fee1c4a85cc0c1018a00c285bc6950faa42d6406881e83bb076c0ee8648a167109c1f147bd902a1ef2858c68b173d42be03480df00f542b6049842507b542ae67b84d519f5428e0498347214542a620f806f075a0d141d043bb80d203841dd807aa14f01a420f83b50741429603480e1077601e2851c3f9083a0f6a850c6950666206c40e877aa13f13d434383c90bb2136484ec6950f62426e41488188497077c12550998cee15a484bc8090fa720743e950958d2a1d1c3fe88208a2f143435844e18d0e145c27084150d79424e34384f50792137a221c4f109b510ce21984430191424633b86bf211f201c846c829104d422e2dd867aa113195c33c445b88b2116c01850878cf2421630d82b4a1071a2415683110609) (ReplayFast.packedGroup 6 0x202c406877d03ee08b40f5862d0c7a1a6491b8333062615d45c952378c5a18f434c857517bd482634086e900fa01c414f91fd0d162e7c5f482ef198643ac10486410c6a481c176820b05521a3464f862d0c7a1a641989209056a1d6c3ab87810ffa1ebc39982350b7616dc6188cbd0ae60d641ba8c852467113490bc4f308d94826345862d0c7a1a6491950eb855247ac183822d21d5481e0d39140a3fb0824320863502d247fc17351e7a40e181a699c0e502f9292e89a807c8ecf20ac360c81d0ecd0a7e03e829f23ce28443608333045a48e2360c9fd0d1629a4340877b0efa1dfc40e880d0f021d9c4058831060e186c3608a4b0cf2299a14fc20902a2053c9028d3080fb1ba414f8d8523fa01f466982271b1235fc16982d71b1635540a791e680fb47f403e92091a6547f603e8d33053e36148fe81611b110a7e03e8d33053e01a402580df02c601da14fccd3053e48f437482d71b110a7e14f9217029e355214fd23700c21ba415e868b06560a7c069818f035635540a780750de620543868130a46f01f4699868b00e6485c19581af1b2a36240b28a4b05f5485e03e8d330dd2190431a8d8b23ce05940ac82e6a3cf1a2c91a429f806a00e468791491af901f66c486e900fa06548f482d51b1501f614f8d8502123624374807d23e245246be80db011a052415e923f1b16485c16b8d5522de0a8c03191e71b0245f41298713051a073c3fb9236a42f01f46c48d7f242e088c0ad8cd2a47f0a7c6c281091b121ba403e91f1229235f406d8149057a0b4c16a8d7f1aaa0a8c03281cd23ce094c13487131b0245f43fb828b246f1cec122474d8452365a14fc10923e2035c374807d1b12052415e815f02ce35548f48cd300c6479c11682270e1a35f46bf881500a60b4c0eb874d1b160804143833104a60a7a8a4c08d01b609bc8a4407d9b120bec91b807d19a548de91b86e9247205346aa82d7247b35fc91dc22b1b2d48e6340868b14d227f4508831323d548de374868b1b120bec03e8cd3044635fc88182d71b1635540a6923594d227f41898a1080fb042434d862d0c7e01a491884810972013c03e5231821a044c52046778cee470634a8809103a206a8c3c757229f1ff4399511f80ee444600b817ca1631fdc38347798176030c8c346e98dd2484c90c46e98dd244049138d8b0d1a233471087791a8e05ec3468b81216206a471c851502962e2c25589fc8ef31a345c090b101ee441c0d48e390a2a2e2c0b284a905ed1ba63bc86e915f926f632986768dd31a0415686e903d647023d9d14f0e711d9640e87b28dd348d432d82ad0d021ba418387650ed21dbc414880d0f021d443b08831056a0b240fb8223246e26f465d86c124620bdc7108ce7223e444403b52378d0243a4316863d0d3215d43468c930a2a12a465246e98cb61a0415686e8a46b0ab434083070eca20a43a8862d0c7a1a2c34c82b5246707ac0fb8575197948c63458cc30d1a327428a84ab196148be32b8677059208a41994a4b8d1a1a2c5348a4b0a2a12a452a522da3161ce23bcc68b06521a0415483070eca20a43a88779056a0ccc1178e3ca457203440552298e1202d2913cd8b0412359a912c679089a13cc911c80908de488640e87a6a43f0aa415b521d87c638da90ac2511be1484e90a92132161486e3458a8315aa0c4c5495219a42a2d3290bcd7f1b16190431a8d5505da0b0c57492158d164854188831917d148563458b3d06262bf2875c33321d61d92909c31515d1484615482b4a41f38dc20a8e3ea41b023c126520b8b524262104c1a50411481604791f58d1a47be07b817ca3b70ab418c8306904f20a441390f6a37736042e48d92a32f0a5c8cb8e03237637441148e2ea32f1a2c8cb832aa15742ac6695197a37618d4345863f018e06ac0d78607240e465a8e5c423019146ee14b91db237644dc8fa9205239644041698d5b1afe482466d814f23dd482602591f2a387105c20991c2a39744dc31a868b0c7e472c03682d3065e087c0d792078b321272902c68b034e452c197802b002e0b4c8f98cdb0402480e1168d9ca40303648bf51ff81ee452a8fac29723b646ec3459141018e069c0d581af23ea181a8fcc1d7040147d68fa8161225247e40c191fd99a647ee1198d96a3f333248fbc2331a5544a605d80bf225147d631a863f093a16648e5d1cb1afd47c68f88d070302343a8f8c189030634ca8edd1db02ce476c8f98017009601348a591ed23e2088469b814b1ab147c611091f0a3e701a40708076a3e3271c34689cf009a05c46be51ed80d606ac8f651ef8d1a273c0b889c6a3db0b540a351eb855247028edc22723b547a60c981911aa9479e09580ed01ce34ca8f2c24523c702d48ac8736a3c30a5c8da51df81b201da8eec06901c20ed403f51db845233fa8ecc68d1bee43046fa51d783a2161c10a51d581da1b728e9c221044e335a8e8c15b00ed473e0c08d3a8def201437b51cd8d1a33dc8608cf2a37744dc8dd51cb830234e28ddce032326035c6ad81932375464e0418087011235fc6e381a7232546ee7018d5b237645b48e282890d160ca415e86dca393018c09651c78b92377a8e2c68d082a10648e1cddf2182376a36ec0630db946ee07280ed2375470615a90e1060d46fe4148764a37b16042c38e52a377452c6bf51b98d1a024c86083df07fe)) (q (ReplayFast.packedGroup 6 0xaf41948dd10daf0b0c8f38d331b1603b40a780d3031e018491d80750dae1bca91dc0bb017e00cc01a803b1a3a390c7195215817e072c0e89214a3cf049469981b123ce38cc1d391f5891238d28f3cd331b1602ec05f81810306351c68e80511c8710140544dd18d160a6415e8329029e374c18883151ba228046998d7f0302059469c4299829e034c0928d33031e01842f98d7f010e1e9c38987f70e0e390c05a82991b3a08c46f242999a6635fc14c8dcb229234da721c0c70d1a190431e86350d1647148e18de91bc2181c0d782ed1ba6497490983cb1bbe43042d145f39a6648ec0c78227029e034c03080870f4e1c4c3fb87070e5e17cc1118e428be717cc111822b24ad44f60c18d169ca737fc8a58dc28be701840a7818f0f4e1c4c3fb873b0e5e1c1c04380d3018e02ec34581d1051602d410a857d0546181c12982450486491c2f98301035e38fa721c18f018e1a2c6d281d1051602d410a918f0afa375e3038e1c9a6702fc34681a9249a34cc6eb8de09a6706a40d38209018e02fc34e868d0d161a648fe8d33227a479c209841b082e449c8ec86070b32394c71a8e4d0c1a0f7c8dc914307f209f4707843b1c860cc412b83ab150d44f634686350c7e0224045913d1bed479e8fe81a9034e08240c7806123ea37c406991e7249602d28f3d1fd018e18d4345863f052a479c6ff524ba496053c92951f5a496053c06991f52496069c0c780c7018602fc030868d02fa00ac01680e507c604ac38987f70e0e1e3405a828d051e086c71b8e3f0afa16648ca8e34a4e70a341418e06a4a747d4925818f00c21c144028711026134ce8fe91f5249606a40d3818f00c238e46fc80d301120a3492980b50e0a20143888d32a4a706a406380bf0d1a49bc9298e58a4df031c3458411082a393c732926d8b32181a8fad1f503520af49268de124ca36ec1188e62a4cf172472c51f5a49a02fc34691f51baf375c17e8dc69baf49348e181a71ba6034c0b58235031e0184044828d016a1c14402878b1bae377c2e48de91bca08cc3068dcaa4c7018401d83ab00e9375e92691c3018e02fc030868d21820f8c6ed8335068e0e441d38dd6a3871a348e151f5818e02fc346868b23ea104c20d8417224e181c2cc92531c9947d692592630f1a1fdc38991f524da47f49379266a4e30a546ff526fa4c61e2c4028705031e0184937526da4c61e2c4028705057a069c0c7806124ca49b46d6926f81120a34935c0d30169498e15e80c324c649ac88d8db1818e02fc03080710d1a36e486083e31b6a0cd41a38db1072149b68fe92651b4149ae93182bd018e030c05f868d043200bc1f182311cb9498e8fe82bd02d608d493185c924ca49a66d09267846237f2932c0c32235498e15e9262a2430af40619120a4c7030c0308219043e075c2be919524be370c1188e68a4bf16646da82311ca536fe11682331b7d49561d38392a49f15f410d524b8412492c6af82331ae9492e10481a91ae2492c0d38d67249a356c8fe8d5d051a034c0c78061011202d438487c50ff2030c9278d5903ae086c2be925524b71aec2ff524f8412493a929c3e3005a05f2927c2311ae9493610480bf0d1a494c92d924d249e342a92dc20924a6089c6af525381a6497c929816b046a06a40c780c700c2089c111925b1b49498620d9126a4bf088c11580d324a605ac11a81a9031e031c030925724b7491c3fb925aa4bb1a343458b2d06262b8292dc713031e4966030814f0261495e6df914b1bf934ce0c780bf00c21a340a78d330255494e0d39253058608ac71e5253834e08249298227249149563068d78a4a708249268d0b017e1a34927d24f02f9494612982a2a49f082407b81891a614936104822322923562925c68d0826105c6b690c11ad50bf617e8250a3eb069c0a7818f00c247d46a380e7025947d605f91f4a493381c1618d5ea48f0a2c0e880890d161c1c39780b5042a15f42f98607224e3992922d2131699456600880b522b21b62921c7c50e7936966d2915d1bd9452e0ec914aa4830f8c708523f83b209f23c8c7770f2148de04682690499486e1f280a8a35346a405a52178e0602d2904cded0602381a8fec09122dd452e0488267049d43ae0eb91789a6f060c68a4a4b8306342a405c6f70dfd1e9e076812a8ea70c041214733834e0caa17ec02b02f90a7e0448242846b190431a86e900fa082411a82ed034e292a11ac6e9246e482403e82fd229643ac038829f23fa34dc88882050c5a1a6431e85730ca6082c11a85bb0cf22024405881d101a1d4c3d3877d0e660ccc1ac868d06262e045af82b506ea189c90b8b76846b26f411a914f101d34de11982271bca26f416988091c7a207419887530e6748445a6470d8c0618f431a923c85fb48dc03e82091ab20bf4904808f0dd20af4030869d0c8218d434c829f21d6052432980d30326481c176820b22de09e490282971a6e00dc07386790256203c38687fd102a1ccc37982350b7601d217ed209246e01f491f90eb240e48346d08dad243605ec6d28233053626f45a6880905fa46ce40e91b282f7023c34682a3017605ea91fc07d0dd24444100914b8412190431a802b03ae452c1765111811e1a34888523d883e167291bd23721d548e61898332a1d74824374829f00fa01c48fe82ef0d022f9c5ce831321d548de1189209137a) (q (ReplayFast.packedGroup 6 0x3686940874f053234cc06380c3017e1a3494883e3249e0d1c6c64d3b87ca0f7a690cd5d1a1635648948af5839e2bd2096c061029e04b20f7cd33053247f48be9281031e01843a79271016a348494892931bee45c419e8703102e1e4c36c8701102a1e0c94081d51a660a648fe917d017602fc0308181229234ec6d080510072390c0548df307ca0e9c1e7836702de07bc00852938e9e34849488d33053247f48be9281031e018493880b50e06205c39b8301252a090c1299292a52b1d3c14c838d0186072c31e86350b3a086a949d14d03a9494603080b50e0a20143c58703102e1cdc1d38337072615f410d81cb24a2090a948c29923fa34cc947c235251b46ec6cc528b8b920f52721c0bb017e390a8b8c29923fa34cc8b85271851a49c2690d2810e9e34cc14c91fd22fa063c06380c3017e018434683df07c60fe48a18d211bfe37cc14a924f016934869408d33053247f48be818f0186018414680b5249e34846c65289871a18d431f849ca49f1c14402878b066a00bc03083a7249e0e4a943c1831a4d4a0e15e8218a5031d3c1c68d33083245d46cc91431baf060c696474f8c1a075614c8d33031e031c030868b0e9e36140ea8e07035606bc7018d5f1c2a181c936814f01da15f470d8e0f0752105c09690bd0729075614c874f1a66361406381d5231e38749368e0f082238448a1917683ab0a648fe874f1bda0a346998d85060245f40c780c700c21a34340868b016a1c0c40b871b0e6e1e4c6eb8e0f21823844920926d1c3a17245cf8b810492091c1e886b709a2135c0e9c1d503a6178484d526d8d1649b2920c28d060200340078175079a09226ebcd33053247f48be874f1bda0a340c78061016a1c14402878b018e02fc3468e1b0752375c1c98335067a49026ebc0c70d1615f42bf8dd685830b1c160909aa4ef47546ae5265a182396290ec29923fa37c4699917d018e02fc030868d0072073c0088245066a172490e517b81da20148bd474f8d2e1a643a78612a34f053c3d35175a34e395c2088e5e9b7f38e40d68d669a571c0405a474f8e9e499412b8253053208cc6df91751a55499614c9255a3fa49523a7c29923fa1d3c92ac2331bf91d3e34c82990d3a47f492a827d2286031c34586070b3234cc8be818f00c20a0c3a781af24a649941988d911b261044371526585061a6414c869d23fa495413e91431a6645f40c780610d1a494c19883010dc62d1c5a683cb24af08cc72e5255853247f4699919724a608cc6cb92471bf9494e1198e3ca48f0cc41808a76a2c3060c8dc5127a4e60a1c6f8474f853234cc0388dbf0e9e499416b82d303610a6689392470c1a0a62893c299044e08ac3068e1a9b771a3420984171c6e1ad68608e3485330a640d586b51b4b369414982951ba536966f482911c7d1ad606982990356494c05f86b51bd238fc7328da51bfe09440ec82231b8536966998d99010e063c0309127016a1c0c40b873701760c040e8824304a644aa35ac0d3053206ac9298d330d1a1ad46f08e391b2a36946fc83011b76105420c8e47a2c239626ddcda51bf207446998d95010e063c06380bf00c21a3405a87030e0a205c40287370f1609242e48e5921820f8c7278335068e161c92a8e469b4b02fc12881d9044636ea35ac0d3053206ac0c780610d1a1a2c20d92770d6a4a0404380b50e0a20143c592571b4a374c6ef8dcb0d764a0a942c33117a1369611382231b494a0e19884d517a14a0669992808d6b49dc69986b5250335fc1138d84a4ef106c0698d33031e031c05f80610d1a49dc11a8d7f250245f46c091bb016a172486083e30e0a46bc6c88335068e20146c6878b24a94a06699927fa296088c6be52778836034c0c78061010e02d438288050f161ad492b87070fee1f0c14c81ab24f61aec93b84d51bee48dc93ec1831a4949ee6f8923724f3060c68e5277831e148293ac68d0d1637c46fb86bb09aa326a92bc0c7017e018434683c107c600bc19a834704a237cc6e3925723b11ad620d80d3031e018404380b50e0e1fdc3ba8705100a1e2c38188170f261cdc14c81ab018e02fc34686b521820f8c19a8347228634dc93a81831a4549d6030858707260e9c690c1831a41495e2c392548d6b021c20d818f0d1a1a0434592751ba6485471b84d50b922e041228c9f07a60f5418186b524ad49d634686810d161aec1808b8506462e7c26a84d30996171c2df8ddf24bb0b1415f909aa49b17245c042998532493292bc5e106820d0c0c2909aa4a70a640d6924d9ab608ac6ba524b817e072c0e882511ab9292e6aa9237149548ee129824ca38717246f85193903a200431451018e621f1438a813295eb094c12146d78d1a1a2c92e8311062a2e122f9c68d0d162bd45e88319168d0a6614c86d722020a642f981af1bc2470c8c98d331afe053c069818f00c21e9c38981830fee34543839237016a371c147860d1bd1440614c85f3248d374602b87b382ca04622f9c5f30daf0af4880429985321b5c2f942998dae34cc14c814f031e01846bf8dd30f4e37443888d150302201469c8773225248ec6e3828d063b0c0418e46d79a66053c0c780610dae35fc6e9808701da374468a81811a7244a4129923b1b8e0a341809247229236740e787b30485491e6e582331bc948ee91b826b2406372a6e8cd33030635fa14cc68b0532) (ReplayFast.packedGroup 6 0x34ec269512b9bb615fc6f24d3381261a346994b9b973602cc20e912a9a6710740718d3307c538fe8b68e3ea25337a41138e1c8b8f10741f144d3806a0282265c4d51bbe1a2c35d8301173e171c2df84cb09a6067434087070fee1dd492e8322a24b02d438487c50ff217fa5cdce6309aa397c26584d324c2067404380b300c21a2c8948df7051e2e6c4698e37065e0af406980b50e061c143838817100a1fdc39b87110eea45948b848d39bee1a2c18086bb11ae234c06480e322492e6e73184d51cbe44a46fb828f24c20674043806122c249aa386c41f1c9a1a2c3868e5d0afe2e6a8b0ce6309aa44a46fb80b30d1645848f3c7090f8a1fe472f828f24c21aec20f8e4d1cbe17fc2bf8e5ca30b397c31e86350d164612894c4d5225146162d391b1173545c6059868b22c2377c0e8828f033a021c34083010d76090c12483230bb6171c92e5129812245bc1288ddf03b2088c6dc4d63812610a43468d629cc744a43068e150466398a8b2c2e1234e0f0a0b7c16f002144ae346912aa2c30cac71b512989aa02cc3468423225244ae0498d6387c6008c6b151298c1a495c70847a78122094401087a6a24b38446fb869d0d320374890cd2504fa389e12b92469ac71a340498af507bd1e9e34e86990122093412880c903b21e9a6a7c00d072134ce01180c895eb10fc06447a781ba0a023a7c09104a200bc346842907c50f16211863d0c6a1a2c048916f063f168c3034299a4da183470741d5a286349a0b6cdf91a2e13548a18df68167034c14c8d33018e1a340b680b31b224304936929081671d3c6b181ad035e02cc0b68d33053247f48be818f018e0184346868b1a9e07540f790c1063e483c0768301170a2e040ba85f50e3a37cc4028183029e0f1436d87111a5a1e9c5b39165224107be8b0917483ab353c3a780c7053205b46b181af03de06b405981d51a6647f48be818f0176018434680b50e021c0c40a88170de61c6c39b87931a9a2bd48608da101da05d41808e3723ce053c945800300e936866b38d6d24824a2a57ace3506022bd26b1c29923fa358c3a780c702da07bc8b6828f220637ba6b1c74f053207540b68da1016634cc8fe917d031e018405a9125220606ac8b68d33053247f48be818f00c202d438188170f2602cc34691291c4e43046b1800d01da4a2c6b64d639a66358c14c4e2782da389a894c29923fa37ba892c7070fee1f0c38188170f261cdc38d917d031e02ec05f868d1a9635348928e35218206040c18e371a8e34742e4805124360f4a892c68d0d160c0457a8b85170243046d8c6bb24cd353671f912b0602094c0ba800b0485352e346868b1be237e46ff86bb0a3a070c5e8470b8e1602d2698c4f706021a0434585c909ae49040e9cb9f048e09241e886b703a50f0e6b884d51ad90c7e6bc84151ad907be0f7828d051e38d49368e3e83df47f46f88df524da49c2059c1ef035a0c7c3a7829923fa05b469080b302de05c40ea8d3322fa063c06380bb00c206040c183c3082a46e46b68d4d1a4a45248948db904a6073c1218739100a1c4409643c3830602cc0b781711be644ac69683cb0786094c1378b6d048e370c8b28739100a1b6a690d1d9082a37fa18fc1ef035e0a648fe831f1a42348e93892949a4307bc699829923fa45f40c78061016a1c0c3828817100a1cdc388816f02e206b40ea8d33053247f48be818f0302060c0968d311a1645246904af58302060c6a58d23229244a457a8db49a9f0a648fe81d522e24524934431f82da075414c80c70d16181c93681831a46452492f41ef9a660a648fe917d03aa05b46d0818f00c207bc18f81b1224a45b414780b50e06205c39b868d02e236c46a78e4e9b6305c4699829923fa45f40ea816d1b42063c03081ef063e06c4892916d051e02d438288050e221e2c38188170e6e1a3426a9185218206040c18d4d1a4a45246d89128a30b05bc0c7812d1ad5449614c8d330362440c0b680c724da389a18fc29903aa05b418f8da18d1a18349308e4f24de499218fc29923fa05b40f781ab1b420a341808d3322fa063c030868d016a1c0c38388170fee1cdc3ba874f063e393c7328d4fa18206040c18e591a9e349c2e4912904a6091a18fcda1051a0c0426a8df30d760c7c3458181037628040af81591a8937ce34691249b431a3471a8e392182135471b41efa3b213546fc416d9a660a648fe917d031e01843a7928102da36646c08da1051e02d20b6c1ef0e9e0a648fe868d02da37cc5c09185035e37c471f924f0b9238da8c2d185251137ce8c292810e9e05bc90e81af1be64a4a94acdf1051e38fa6f9c29923fa34cc0c780c7017e018434681b122da0a3c6ae8df909aa04b46fb871307c61fdc19a83470f1a0e441d38df2a30b07bc940874f1a660a648fe917d031e018409281ab1b7e37c471f828f016a1c0c40b8793249e461471b524f9a660a648fe917d2502063c03081ef0e9e38fc6f8828f016a031c06180bf0d1a0f8c92783471c6505b60b6921d035e48740d59288a52748740d5829922064a046998d63a3fa45f40c78061016a1c144028711025a358a90ec1ef25021d3c0ea8d33053247f48be818f00c237c471f828f0302060c05a8d471a3a1c0c8a49129102e36b412986d90e6e4872721c6bb0a4136c61298d33053247f48be8243048e073c6e185c91b61)))) (q (q (ReplayFast.packedGroup 6 0x21c05980610d1a1a043459165016a1c0c40b871b0e6e1e4c1e28e0f231a1e9c2448ded24124aec70a43c581e2381c0cd816f010e0e341e28ded2412353c0ba83a701ca03a40768e0b1a7e357c0ac8059222d4636346918ca34f02cc3d3516d871a18d431e85a70d1a1a2c7038dcb1c3a38546f9c6bb0b0e326a6a7c08700c203c493980b50e0a20143c58703102e1c6c11d816f2412353a35ace071c963872078c16f01661a3434582970d6a01b48fe80f1081e45b414c8df31c7e038c06489810bea25e26f9d26102de37cc926516d871a34cc306917481e3064435a91fd00da0a5c0b780b30d1a1a2c0789251065e0af417091a7053245b493280e31a66032404689790b9249f2932c0b301c60324046913ca34f021c03080f31b6a0a3c05a8705100a1c4420f91a6a4a303c435a91fd00da0a5c0b780b324820a6492892670d7236c2928ce3f01c634cc93246b98d1a1ae26d8c68d0d1637fc6f886bb01c636c2920c421084603cc6da91e71c9649328f3c41f1c69392e346868b06021aec5c24db58846107c72b40f3883e37d2078cd310d6a47f40b78087016601843068d23016a1c0c40b879301e64a9404380610d6a47f4078860d1a4602d4036816f01661a346da86b9860222ec2e5c0e3019103c635a91fd010e018407884231a4602d42e584211c71172e38188170f26108c35a91fd08420752078c6b523fa05bc04380b300c2108c69180b50e06205c3c980f101e737c471f8d331ca638da078c08700c202d438188170f261cdc38d80bd0d6a01b40b7868d0d021a2c6da830117022e1492881750d761ae4725800d001603cc07890a30486479c2ed85cb24820f3a8fad1f51c71499e8fe816f01661a3492692911a66499c1808b810b924a4a926c68d1c9e37e473290c10602493472c52a58e06205c3c986b523fa493c0eac16f010e39946fc81d51ca639628d3d1a71ad5394e19e928a9b6b1c1c3fb87c302de390c7294d4d8336067471c46b581661a2c195816f01661a346a680e31b6a103c306920f233a1ad26dacd4d01c605bc04380b300c236d471c8421032218346d2919d016a38d4382849b100a359c38892a49b6b3534071816f01661a340ce8db50c1a38fc8ce8e3500de4304932ce3723860322920c5032135470e3468091238625e28cece3f1ba61a3431e8635071a161c2d3896f12e603226dacd4d1ba6021c030841d083e108c71b8e351b4a38fc19e8587016a1c14402878b07260ea471e4d4d82de02cc6a691411b6937ce24481ef881e07ba6dac40f0d1a18349308e650832105493292b09a9b493c0b780b30d1a1a2c6da860d1a9a37846f486bb01c625f46d8c981019135360cd808700c236d43068da5016a1c1c3fb87c302de1a343458d4d071a43046f9919d06022e046d88b84a33b01bc059919d033605bc7214df38336021c03080b50e06205c3c987370e3605bc3468e531be6038c18081d124820f3c45d824307ca027c12980ad1a5935366d2816f01661a3431e86350d16169c9588d4d0b0e25bc5bf8c9b06021aec8ced2af1bf1353638188170e6e1c6c0cd816f010e394c0718d4c9b6b108c6d2919d083e36d28cec19b010e018405a87070fee1f0c0b7863d0c6a0e342d392ab0336021c03080b50e0a201439680c102de1a3434592bd0b0e2dfc64d830106321aec6fc919d04294af60cd808700c202d438188170f261cdc38d816f0d1a1a043458e651ca610748f38301257749045c08b8502ea0f3c2e185cb0d72140c07980f121354ae63c492b7902e1e4a95ac09101914ace04983de9a9f353c0ba52b18d1a1a2c7278e570d762e144be83011bea4abe048824d255b0a8406452ab9bc2390c6f44db582de1a343458e4f1bb6395c35d8b85060237d48a582231b694aa66e392371a294a9e68e92371be14a96076812ca54702d43808705102a2014379878b00ea000c1c852a181c64a5a94fc68d253b024c1f1529b85864a662e48ae8a52f01b4064431f8c7a18d4345831e83a71c6c39b879303a54a561988b4ca2831a3434580b3081e4502949c4891c992e6e0cd808717354a462448e56a50302f415141d386020a340cd80870d021a2c26b84d1248217240e9526b8d6e426a934d1432279497e213925ea4cf12246fa525f81661a3492ec68b2281495e2448ddaa407024412881d9240505be0b7924f81661a34345924788424502729cdff012245bc6f482231ca5398e1c684111cc5459614382911b954586346868b016610bc8a0c5450a79398e1e28df6973703b416186dc82df398c5cd816f22ca45040eac1d5010e066c8b041d5819a07528b0ce65051e1a348608e4f0832024c03080b50e02205437d91611c2a450c20e8d3b1a4d45965cd816f1bf2024c8b78de122c245920b7c0d302dd48762bf8b98a4373784732863d0c6a393c2d391718b0e2e620b7cb9b1cb205bc8a0ce391a6302cc8a0416f9cc62e6c7328415010e01840cd8295016a1c0c40b871b0e6e1e4c0b791fd1a6237e20b7ce631736399420a80870336018414a80b50e06205c39b8de102de37e42e4830103a209220b7cb9b1bc2398c7328415010e066c0308295016a05bc8b2c2271c290f1e402878b233105be0488703102e1b6438088150df62e6c0438061246e09341288d2704a6072c01a84d3078e05ba69dc2571a7545860598d329a77) (ReplayFast.packedGroup 6 0x377c1e2806524c2392c26583b5016a02040678d249a630c0424d868d082a17244648b8109aa074c40b8703016a033c69383b5010134861da80811bad1f4631a863d0b4e171c06f8d211c6e374c71a8e3f233a161c2e487d09a430c046908e5f230a1aec2468e589a4312343c1c3010d161e0c2e48b9f0d76486a3c1c6350c7a169c72b8e6509aa1e0a64cd28d00f91e1e079860d08421e1a5bfcdd31c6a38fc2c385c914ff03c43e8c17117311e1e20f87871c6e396472f83010d7646123c3c7871c72399418085c924351e1e31a863d0b4e1354920878301e2172471f47838d1a0c047258b7f1bd21c6e2c18e688b8f003c346863d0c6a336c6758cf71a060c042e48b812156126c2d3917119e50f8e6ff863d0c6a37d42d387a724e903ce6fb860d1bfe10546e38065001e337c06f8d8107be45f4346863d0c6a1a2c07983e3016a033c68b808d009202041da859f237a49d46fc853d087202a2227c15500ed020602480df01010f8e6ff84151b8e019438288050f160f8c24d8df5067a1e9c1cb43e38e0e1fdc3e18dff082a37e426a8d4a81e737fc31e863501e6108420f87a71bf2169c93a408182ba02021efc3df051a0a2c6e943df8e3637c2162c42f063d003e698800e846b018411a80b4857f103c208926d1c6908d60308705100a1c44941812a82ff29fc6bc40b39c2237b42e48e1c801f02cc89a817f001e47ec6c241efa4e6449c6f6417f801e08d4059868d0c1a0afc6c58e3f011e05fc01681ef0b92171c71b41ef83de0afe30680b3057e47f489a8d32857f348400780b30d1a0afc162809321820f8c6c8802d02fd0b1615f860d1a4202cc89a800f0166364469d806f255d0afe3068da51a42003c05980610d1a32641e0809307be0f8c1f2802f005a0cd41a391071b1a36646bf91af00760e9c20c83970f0e1e243c78815102e1f143c186d90e620d9c1b28251001e08d42eb854f00c21a048be8d8103a2475c008822b04460b1415f844f0fa134ee007928e9a43003c11a80b31a4247f469f8d3b1b6934fe062860d23fa34cc34680c1016605fc015821b0c7a18d41c6859c9a67003c11a80b31b3234cc8dd4d3b81e61724699841f1c9934860598d33193318340599135001e08d46cc8d7f24fe46ea53fc5c91ab91e9e6ff85871b8d1c6e1488dc68533456c37941ef801e02cc3468d8b1be2023c8c8817e83ab067c0d18d71041236520b7cdf7229636e2007c0d3001d03c66e98e3f0d1a18f431a85a71c6a161c64c40ada2ce1e22007cd31001e03c40b7868d015a075407486b5001e0754346920f1c7e430420c81ee83ab003c14c81d51b7647d20eac1d5015a05bc34686b5860217ce1988b4685330754056800f08220a6471b914324f10a660078417082203c40b78301228208ec34e868d0d3239648a1827d1a4e095c53f41d5801e103c07880b303aa0a646b184111c2107560788e07001e05bc320863503aa383c8c684131c2a126c17686d683ab003c0788411082e384492f8e14815b003c078816f0d1a190431a80ad24c203a40ea8419082a3484048916f078a07bc860849b05da38dc1e9c3310be50f163468e4683ab37fc048916f22ad03a68c78e1c815b003c07880b3015a03a48ec841322c237e2074d2691cc502b620787a6801f34c40ea80f102de021c030868d03220f148fe9127016a1c0c40b871b0e6e1e4c35a8d3f1a7603a471f8e35218238dc8e185c925160f4c00783e5048a094c12b8d1d01ba02b2074d241224e0644043868d06022e0445d8175001603a4076824304a6095c12a91b91a9e368472585c9249a126c7264d3b9a7e1ad40c8808700c2075407883c523fa449c05a8703102e1e4c38088150df605bc3468d531c7e394c71b80932286107469d8d1c9aa734fc35a8191010e01840ea80f1078a47f489380b50e0a20143c58703102e1cdc38d816f0d1a1a2c1808b81170a22ec0ba800d001603a4121825304ae09546a785f1072d353e6a98d2d1b86015c70d4d3f878a47f46f783c523fa37c40c881d501e2449c0b78d3f0daf1b5c2f94d3fa3fa021c15e82d724ed1ad60c8808700c2075407883c523fa449c05a8703102e1cdc38d925524a601b40b7808701661a3418088bb02ea002c12182570846032406e91f6878b06440ea808700c20f146d280b50e06205c38d87371c161ad46a7816f047649046d28191010e1a341808b8102ea002c12182572372089c8e38de88d6b382c07880b30d6a479c69f46b59c1606440438061078a369405a87070fee1f0c0b786b51bd2495c6ce51178d764a12705c3c503aa0e3470591170602353a88bc6350c7a169c078816f0d1a1a2c5c08b8516fe17c48944e1b81ba029a705c1d50d6a480c6e34d9d9c86378235ac22703a90f160c881d501e21ad493983c51a9f089c6e943c5810e018405a8703102e1cdc38d81d502de1a3418088bb02ea002c121825304ae095411383c49a7f1e9c6f846b58846075407891a7044e371a1e2cd15235a36720eacd3101e2021c0308e0703360f1470e8295016a1c1c3fb87c303aa383c7038e1d033605bc2448e431c2907560788e070336021c03083c51c3a0a5405a8703102e1e4c0b780b30d1a1a2c69f91fd1bda1ad492381d49a7f493c8b643c581e2381c0cd8423078a47f414c8ded1a9e0ea470d43c581e2108c703819b02de)) (q (ReplayFast.packedGroup 6 0x1cc439687c5100a1c2439c8249079644ea1e2cded1b8e08a46fe41d58d3a1a6413e800f19be17cc671416d810207541e2816d1bc2135435a41c9810207246fb8301001e33dc708868d0d160cc421c80d900921c0421780f18a7a01a407847018d1a2d1c3458b51001e33dc0348e590a2a03c45a444399bee384434e869922410726211808122ca066c043800f0d1a1a2c38d8cdb1b8e372c03480e106020cc406b88a9169a2d1c1e483cb09aa2d0c05a8de10e0214f440a853f08721cac0e481810306052469c8d1500a201e238dc16d0d1a108c92e45f3801e389c66442438e0e02d20b6c065010245940cd808703aa01a41e2804902da0c0438d86b509aa0cc406b8b4d079602d438387f70eea0c7412185f31c551ad602480690c8218d435a471b809201a432086351c2a135435ac16f0d6a1b5a0b6c049012a01a432086351bda05b41e9c3d302de1ad617685f382b6477a1e2c69d0d3209f489e830122ee0f1426a8e271a4d0f1634685f283ab003c3468cdf19c642ac35a416f8c8218d417286d681e312ac25380788103020405f818f01e2362c6c98d7f01160194148860d193236648a59237049a094420a8d7d1a1e094c00c803f02de033c04b416f801e334c1f383bb1b1903c604080bf001e18f431a80f102de33ac30681d51be20944017878283ab05bc306920f1c7e36940408dd3242a38dc0078ceb01e2063c05d80c30b920ed41e28065001e33ac0438d1d019e02d438188170e6e01ec122804d04b636b20b7c6410c6a18340ea8ddf0e360bb46b682c30f4e05bc72e47a79cbe18f431a868b06022bb457485f10b3e2b9a38dc1d501e2003c67b8e2902b647720eac60d01e2020405f863d0c6a075491b8251005e1e0c1f141d58102190431a871b05da183407880bb018607541da83c50c8218d4176913d06021e1c6eb47838b3e429a38dc60d01e20e3404080bf035a1c4c1da878300320124128871a8f0702ec061807a8e3744f438d924d1c96375a38dc4d5250d1c4e0078d03215633ec7258cdf246e05520b7c22502dd171e1cd807a87c7003c0aac183199103ce3468ae915c20f2456e40f1810e0204063919f063e45d40798e371ba638fc71a9215067a161c0788d6701da05542e48df1254e452c6d6803f0f4d055631a8dd3018e0c7c71f8e350b0e18f42d38a7e81e3031c18f8e3f024a36fc26a80f10b9249ea079c6350102031c18f863d0b4e190434580f31bbe397c8d883e3018e0c7c72f91b10c6a18f42d3868d0d1606b472c86bb230a05c464d40f38102031c18f86350c7a169c320815505da1c6c079823b2296171c38982c31ab208946ba45c7858a44ac8de82c58d1a171a079c6350c7a169c07982c51bb6371c6f283010b92487238dc6350c7a169c3468de91af2395c1618e690b06171e573817116550f8e1768d6d05862b9c59d831315f50b16161871b06023572079c0f306024a620eac00f19be0c042e341558102031c18f80bf0c8218d40d682c50f060554128817305ca1b5c26a9237250d05561f18df881030204048825100421cec040809104a20084007815519a6037c064860d1b3235fc6c586410c7a18d434585a71b22161c0ea82ed1aaa0b0c59d86bb084236520eac155001e334c040809104a205cc6c441558102024412880210e76020411d81d5254e452c6d6803f1ba60194306920f1c7e38dc043809104a2072c71a833d0b0e05546b380ed0f4f004436c88170f1246520aac635001e33ac040809104a200ac01092370c8205520eac0810122094401081d50e77038c20f80c882e7037c0b941d58102024412880210d6e0752389c1832551075631a863f03aa127217fc2ff24d50756040809104a2008435b81d482ab037c0b982e5028e05548f846b781c6132e21080c883ab1834040809104a20b1406f81d4858b18d431e85a7001e1a343458cdb1a0633cc8558df319f5075601580210c8218d40b982e502ba051a0b9c0210032474204bd1a90141020631e86350102025c64c819b0332353471b8dd31be238fc6b3849b0b92169c71a80f10b0e05cc5cc4097858a362c0cf81d5012e3552162c19b033235346b3809789360b12040d17d001e02043068c9909961adc04b8ceb01be0f7e0078ceb00de0ed403d83cd809601248f840978c8218d417683df0d160c0404b8ddf1ada397c03281d101da0b0c5768ae90be2440410a40978c8218d417683df0602171c06f80970f4e0c04161817f2489090e26a83c30586378204bc3010d1a221c4448ae115d20f2c0bf85c9079a03b46f481d1173604cc38987f70dbe1cec00882430066025c12980a71a591ade265860d193218d431e85a70d6e2dfc71b46b78c6a183431e85a709963264320808105da0c0435b8ddf1ada397c8d882c315cd1ade265860d1932190431a808105da0c0435b86350c7a169c38d87a79bd21e1e2e492448e370b0c6b58d7902fe45c235bc6350c7a169c5748ae70b9237a438d8e568b8f003c66d8cd12536340a265c60d1932190431a808105da0f7c0078cdf1be237dc6e38d5d1bfe01a406f82c3082a03cc5cd83b5019e345c1e2c04900f503ce6ff868d0c7a18d4340868b1bea169c3d38ae716562cec59c82ff09ae134435b85c50b7a426a040c0f30c1a32643c387d10b8e0f7c1e283b5010249e21e2c49b071a32648be8d211a62) (q (ReplayFast.packedGroup 6 0x1a4888807b02d61ba4104843b1c521b5c0bf83c901e20b0c6e385c91bd103c60788af082db02bc0b380df00d2023c346911e8167018c0328d5a815f05ac3748209011e003c346868b19b633dc66880650522022c0ca82c30c1a340c20a85c919be48348a5923704a2094c66b8cc90056033c01f8097220e0f240d48b2d0d7633ea040c08123fa02bc6c98c9901663644208833d02da47f48be8d8b032a02cc6c880671b020a346c280d7016a1c14402878b00da05bc0eb9151043505be6c28d7d045e365a0b6c0af010247f43068c9881d300bc1c440af810247f48be80af01d238dc8da8e0701ae06440078ceb23fa07bc34580b3057e38d4033833d016a1c14402878b0846181c2be8e3d07260e948848e3281d302bc04091fd001e03a467b8439009201b40b640e9810202bc074806d079a05b6070812e81d347f4007868d19be338c0ea830103920cc40598b4d168e33cc1e48b4319fe10ec2028b41074a33ba057c08123fa01b4007862d0c7a18d434c80af0c1a03a46758e371be238fc2e484891c6a167471e821b0afe00640eb83bb1b5a15d47198563196d03a630680af010247f4036800f0c5a18f431a869901d233dc6fb8e5f06021224726859d1cba086c2bf801903ae0eec6dc85751c8a158c5c840e98c1a02bc040806d0c7a18d407480df0912167410d8019025f0efc03d40e9a3fa348c036800f0c5a1a3431e86991a06337c20a85c906022e040e988170fe203a467985fb19fe15f410d90a903ae33bc2b98cd70ac62e4a074c415001e17ec2bf8cfe815f02048fe917d00da003c3468d4d015e33ac71b8df11c72037c20984d50c1a38fc69185c912ea0f7c71a8e530f26205c38180b5019e3474944804902ba01da057c08123fa01b400780af19ee39646fb830101d2397c35d870d11a638a40d8817305ae0862074c00f19ee037c03686350c7e02cc24e815d079a01da057cd4d010247f48be860d24e21c4c06f82a304a605bc126816d015e04bc7328df90b920c040748247078a0af416b8739038a45ec6b8412fa3fa093403686350c7e135436b82d7036204bc35c841f0939093671584d51bde392c718416f88261054732416da3fa49c46a6917d02da39946fc85c9060223248f1824682db47f49388d4d22fa135436b82bd05ae06c40978e4b23aa35e2097d1fd00da4a249208db0816710b49364081810202cc6bf874d1b0903ce02790a4816702cc0408dd31c0e08a471e40f18d1603cc1898b1881d30c043c340b382da02048b2819b010e190431a868b01e202fc0598ddf1c22397c032833101ae0f1c72c81ad05da35b490c82c315b22c0418085f51bee48ec37140b381e202ec05f808102da03a40d680b3049a0944124826b04a6190431a82ed0dae134426b91650336021c340812f0662035c90c83cb058a17142de82ff1ab60b040b742ff80ca1b8a162cde90442370a097c6410c6a0bb43458dcb1c3a49240b7921305fe2bb42f8812f05890bfe0b886d682df1b5c26884d70d021a2c17f92188167190431a82ed22ca02cc36b819b010e0cc406b9219079605fc03180b50e0e1fdc3ba816f0b922e6c6e3416f833637a46ff82c3063902ce0599209248903a6040816d001e0f4c6718dcb01d2387470a806502dd0f163468b47169a13542e48e6481e302040b6800f0d1a1a2c1e28cf71c220cc41e38e5901e249f21e3ce5f0d1a1a2c35d8bd102e22d421e2c08102da0f141e983e3078d0bfe2e285bd15b20bfc58043e3a2ca003c346868b07c603c466d43e38d1a1a2c1f180f10336021c06b8065082a02d438288050f16003c5cd8cd10936466467943e3801e1a3434580f11a050f1e289916501ae34dc0cd808700ca060c6968415173602d46858705078e451a1e9c08102da1a341f1851d06620f4c6f491c51bc21354473816e87a7036402483d30336021c06b806522ca105405a8705100a1e2c0b780690d6a105403291991c9d0f4e02480690c8218d473284d507a51476007868d0d16340c855911719f50f8e34583e3066214746eb806512161aec6f0451d9bae10540b79286878b4594007868d0d16338c6e580e91c3a01940b78e15078a03c602480d9084203c21e2c0650336021c68c80cf016a1c14402878b1736357c24d919a8493024434e869922be09320b7d1650336021c34686410c6a1a2c26a86bb02de1b5c5e882ed02b6293c0e381c50a3a02d485887c28393003c6818cdf0b920c0494a416d82da024412881d9010207246ef8e11044236e20e4c08102da024412881d90042006431e86350d16072405d80c70c0e09240d6812f0e020f12097c57d0396008400c91650336003c31e863519c6372c6af924900ca03b410a85a30e620ed43e280790e2a052409742498176008400c863d0c6a06c412483c50b460ed409e80788493385426a81450dad072634c869d0122093412881d90502008412481c9078b003c8e98cda8493003c67181c981b2472a0b6c08102da377c70882291cb905b634581c9018e181c05d80c30102190431e863502da06b41768249078a0c042f980490e03168c35ac3b500f517ce0078cdb19c6334419882c315b1092634e80810c8218d40e480c70d16181c0b681ad05da1b5c2be91650336021c34c827d078a0c048bb82491c4e3452124c06503a2092410a8229058635d2124c1d100ca) (ReplayFast.packedGroup 6 0x1cd620d925a8e6306748aa4097810a025a378c6830de11cb604487528e57106c721472985222e6a393c06723ad1c6e20991948e2b015c85f416d832605b2389c06f0e7504b60c9812c89a7021426947118d1247aa386c68923b51c2634190908e0f1a0c874407580c201d22e9c6850ba5174634285d08b9f1a142e745cd8d0a173226ec68709b9136634384d8814302140504245811209120bac08702e90e4e033839287a3022c1e8439180ce0e421cbc067072d0e560338394842b019410a413380c604ca098c063026104ae031812a879f022c1e743d581160f5235ec6830d790c16344830489bf1a1c26f44db8d0e136a221c68708850c2e344830a86131a2418443078d120c1a35fc6830d7d02ce03580b28e0b20344014703901a1f7a380c80d0ec11ba640687d48ae720742b946e5903a1d0a26bc80509ad1b8e40a8d2a8dc320543f746df8f021dfa36dc7810edd1b663c0875a8daf1e043a546c98f021cd2363c7810e511b163e787cc8d731f3c3dc46b58f9e1eb234ac7cf0f3d1a063e787268cff1ff43f4462d8ffa1f82314c7fd0f3917f63fe87d689d720a427545f590521f8a229c77708a517ce3bb87c68b8f1f143fc44e98fee13a22bdc7f70f85134640b84d08af3205c3c24577904a1a522bac8230d2915ce40d86948a3b208434a44ed903e1a52275c7ff0c51114e3d1845289d31e8422940118dca0042273c6e10021139636f801089af1b6c00844d18db2004224dc0ed00c645aa240c0d9009245a2227c68b0ec510e632590cc87c7015c86143db81260f6a055c08d01550f863268574843301b410c43dd81260f721efc09307c10876036821c843701b410d421f80da087a128c09104a1092e048824a849f024412743d38d161b1a1e6c68b0d890f1e34586c8878b1a3427343c38d1a13a21ddc68d09d50e8634684e4873301bc1d0414780d6051a03cc06900f101fe034807e8153023405440a7811a029a1b4c64d0ae50d5e326857a868719342bb43418c9a15e218ec64f090101ee034807a85ff192c33f4179811e05e20bec08f02f90bf634684ec80ef0f0403b42c5801e4732160c04d215d0afe0078cfa849b003c67b4247801e33ca104c00f19dd07be0078ce283d3003c66f41d5801e336a0e9c00f19ad07260078cd0838b003c6644195801e334a0bfc00f19fd05ee36786b082e717a4358416f9d22061c73e41558eae02d63fe8746815f060c0c08f3080fb14f422e84ea80ef020490380810d160ca404086410c6a01f489182e9015e037c05a809104a2006409f8076816b02bc04086350c8201f4174815501be02d20aac0df010218d432082e9224645fc04081ab01be023406480490c8218f431f826f23be01ec0f48137006202a41cc836906ad02d689180b4825f1ddc3cc40b5a3e202ce025844e815f03c403ec0810d160cac05f80c3017602cc040868b065602ec06180bf00fa02bc024807b087602a2057c0810d160cac05d816f054501f615e80af001e336c03e800f2292335c1128cfe80fb003c0aa807c815f0204345832b0176030c05f80af016748dc1288019016604bc03b40b3801e055466940af81021a2c19580c70176030c05980af016a172443c83cd0c0e171c18f40b58102371c1498172815f0204345832b017644dc8f480b3054602bc0d780c3016a17240b9c60d10f105be34e869904fe0134862812f82c247c205ac08b1b0237e420980b5227205848e740b58d3a1a6413f8d17009a4314067814922a902ce0078172815f0204345832b035e02ec89b80b3052e022c187868d0d02356c6aa924b1ae20f0c20982a304a602d46ae80af05162f341228c9f17021ce439e8303066620143e2877b0e5a1e5c40e821507aa200432c8341068618a205ac081226e292a057c60d02fd020605780f10102444403481c9017604ba057c0af010205ac00780b523fa07bc0bd922719d638dc7038063032605bc04580d71a8e039c0a581c90352074c8a9417b8102003c0ca80af016a47f40f7808102f607120e9c41324dd072689a8080838b022c104800f19c6035c6688063033e481466680e7029644d40d48cfb0826454a05ac0af010208240b5800f016602d49138ceb1c6e374c703819302de022c06b82851a8e039c0a59135035238e46dd9152816b020400780b5032b05ec67b40b5810202bc10486410c6a0bb405a817b82ce44440348077017644d20b7c0f702c21de488340b58dae05ac37483cb0116459410480b3011e003c3468cdb19c6035c66882c3033e02d438288050e2205b48f78ccc82db039c0a5812a815f02bc040816d1c42003c675911100da037c0b7416d815e47f40368081041205ac34e86410c6a1a640b682e702f61ba488d821904fe065400c80db025d05b6057806d010205ac0b686e9043200640159107017605bc0cac0af23fa003c67b817399be18342e48d0282db02bc0b680df01024444036816f82ce01da0b6c2bd015e47f403680810412003c3458cf719a2337c045819500c60a343068d03082a17240b68cfb0d7605ec5f482530bfa1fcc3fc87fb100a1f143bb87110e121cfc05a8245038a002c095416d811e06a435b40f1801e339a057c081015e38dc047868d05fa05ac10486410c6a0bb43748df10b92183471f40af8102023c34682fd01020824320863505da18340b680af01be))))) (q (q (q (ReplayFast.packedGroup 6 0x234048827d04ee17ac6ad4dbb8ad236e62fe87569b6b0a9c08682b69b630a9c15b4dad83063c826d2c1611131368618c87089b3b16c42db899e996f32dc2bb4889811a023c4448d3a9b2f1d549084d959012363687992109b17153c2b44d898126023c29283c2913322640c18899011a02440c08f249b0b02fc049868b065e0202464c4f90aea13b435a88c89287176c4a14d7d8bd608126bcc3c90b9935d6226846e9223024c047850712212146086811310a135c62378d6d856e35ae36c87ae9223115c1dd488f802a009c10048899ace0b0c7b981891e71055e0ab888f1112009405f8147096224426b3c08d011e3dfc0c48f3e922322941888908914f1ffc13f4899811a02440478f4103123e02447c1571112226448888a70626223a488c3110632244244cc89902ae0c3c3508669091a0f1a6b1c5530c91357613f8d5b802a009c1024d478126023c22e853105f934fe34485729a631a246984157817e0c9c0128147011a34ec0ab8d3f011e3fa269dc08d011e34ec6a348999112009405f814702b2057c6ae8025017e051c0ac8d4f113123ae32b8d5a9133222444c8657055a049405f808d064e23ac18882cb1a760c1c360875e9abf1bbc1654d5d82e202340478f4303123e0a6adc2cb1ab319e4377c6ef1025355615490b49aa7145426d4d4f8126023c6a6c45d0775202e01a80751016134a444cd39111125664ac84ec9a972e042364d479f0a06247a24d3b8302060c7954d39804a02fc0af8146911322b444480bf064e023469d8d391a7f060c7b14d3b811e3fa469cc1c306220c5445f87c311ad34de0ef821a9a67498c896812a9a63176c11e8819237e0c120f2c1e503ce1922696c1d704350f56208833d072e4ae41ea4d2b882a0cf42c383969a4f161c1ca4d2587ba4a74691c509106d348611990329a3b0a440d191a49a33069c0bc4d178cb21afa3bec77b0efa43cc91590869a2b013403c4827904e201a687d0970ce9342e2a7856c9a07470484447f98ff20e422c7c42d07990d462448351079a163c1cc4cff80ae047a67dd0a31e6133de07380ed1e3d33ce031915299df016c0184ceb839e096c14f4ce78d9e0f32671c5590cde1922664c4251991337e0c991890261336e0d383268f9713e42a087c90f964884915847508de0e9430c867499af127c253838299a7434c3be4cd18632422484790e4999b15342b449b58a161ac24c4c66511531b4417f412381ee05e208ec123002e04723dbc7b7136a22a4254898899930d341cc4cb78d8e063264cc6e90fcd0e2e2f186b087030e0400d838a97371b443584b99868e0e0a5c8c2a70db20ad25c0c6b50ae9208e2eb882296ff48843e985670c4611b25a3c45706390c26189830896730de418e4b19827e2bee338849c937319c41734829854e0c5416545d18a3a19fc2e843498c860f841b4805b06920e0a3a0c5f50e811ede3db89b90ca619e440486c110512bc61bc834095db1da4573d0d3243d2b86338813f05cd2b7628983c494ff1ea43b44a4b8aaa0da24d7c557006125d628a84dc92e31ad4408867892b31ea423748d3901219e2464d22b08de186433c47b78d9a1eda462c5570aaa00c244fc457074120de22e83c49053021c04488288f6f22a44c48527106e1edc4d74837906e1ed4915889f07991ede41b87b70cfe1eec36d8087011602242f785d30c4a0c2c4624837810e022c41b844b119225c427b84de9193117441b481b89e6206a41bc97512b222a44c48527119220dc041850111a625c41e28437088e19a41e381a70191227e335865f113e42244da49759152127c4c4490ba456422247dc1130319239e33483c691a722a44c480870116206c24f89589193021c04584ef0a0a142c4b8881b12b11c8e8df87229153070c47d48878aee185433c487990320aa48df830a90532314412c2a90615208e0458089103920868e08678903f1da49158678903b153c2e8481b889a137a40bc0170401205628483ba901b0154054432386020c8a402c0570409200e4028199100520164028fc103423fca402c19f0336068c7e14803833a066c7ea413380c61c6c85e8132900345cc37d47ff8c9a08123fec3e70082025a3fdc03b074e0e4c3fcc29900e91fde02480a88fe7007c88247f18a5e1fbe22e83a08fd3069407e81788fc717b420647e188ba141429183a08fbf05e4899810507411f5e1df807e8b2b163c2ca86488fab1574324434f86a20d3c32447d18af6147a3e7c34b07051f3620f83988f8f18141e647c580d606ac06447c38cd21b3c29383c68f73439c19947ad83123d223d3c1ab05aa0c9a0b0c04b02c11e8e27884ec8c1f184430786b08f43143c358479f835e1ada3cec33707211e6602d83828f2706ac03591ca8f170aa41824787805e08123c2c2b50f0743cc3c0c77b06651dfe8e48779a17613923bbc41f089109d613a82730d611dd61a2838282c305848b4477180420802181c30321351dbe1a283988e8706643a147638c960bd23b0c583066e0e4a3adc669079909ee0cc80ed239109de13d86ad04ed1d4e361832c8e9b037420280aa8e970d141c3434b86960d2432447478d9e19a429383cc8e871bcc8b991c88e7f1d743a8472f8e5e42ec099449b829e126a39ec67105d90bae8d5877085c70b8c31d82ea8e7746841c9473781da04ca11ac06d0469) (ReplayFast.packedGroup 6 0x3f448198f67034203344d9822720a526ce036903300d63f44011801307060fe4835805f0c1a41b47a482931a5605244d950b980d201bc23f91111d113e9e8738fa6a0fb191c31d849ca0e319d4837d0f5056d15be6dc856e9fb7209c4de4fd78172004c0544e93807e025a734c0230026193c32683869aeb03140368069004621c694f824d80ee09323e5c4f31ae90e3e1c788710f95371e6e3921e8b4b11fc2d24871893e439a2d2c1651e9111c623f816502350e3e3e5838f074601ac42189911cd216944c385af0caa19d440490f3244221c41d38e9308e2131c880885888e312944a684711f6f189c15b4871871e16944c38843132216bc3e580690b7a3bfa2d2ce69071e1f2c2d2884300d221c42de8ef79dfe0e9477b487193220e8c03490c310e23bfa2d2c3a300de008c00985a520ca11fc86a83869d2705947494e698f96439c734838f094a3a4a7d1c313117939a63e5806f00d239a27ccc61b056d3e1e7c381831e5d1f2e1c787cb00de3edc7dc854510862644438c5af10e11f2e1c783a3018a02e403687cb074e0ea47d98f9b1f7a151422483e507f23eec85c89870b0e3afe7d18fbe9d2701cc42c47cb8f9612a442147cb80d201b47428e93071e1f2c25589911d2a160c438c5b5130e214e86a89828f971514429438f80d214fc1c7884310e23a4c429806900da3a14749806f1d1e14fc42183a30046004c252848b1d2a0e942c18e8d070e39343e549b38f1a468c85d91a5000a4722429c3a3018a02e422483e500d2131c28790df08aa0c741fc8e9100d201b4742806f1d1e3a5485c858310a626ca438c53f071e01bc03488711cd316f477c4cdf8bde01bc036857f0b4216ec4d9499d9e360e947884871a15e0e3c034816510e23bfa4abc54f0bae15a2438c3a300d20e3c0368ecd1086008c00983a50b063bdc23f838721aa1f2e4d987cb12ad21962a983e090a716bc2da899c906739a476c46c582ca0bea2dec165215d0e3e2de90e9071e16962d2806d00de16841d1884321861b141d3903b0c1a089c82b46c580da01bc2d0903f0c1a171611390588b4b01bc1d1884300d60eac1d490c302ca41c47eb848b029e39342d2438f8b7a43a41c785c507560e8c421806f00d6430c0b28fd7029e21b42d788648b8b01bc0358fdb00da40fc83e884300be0594069814f10ca21b44198e1b0caa201c408908d0d8a150427888530a6221c487b86bd0bee337a1c7c5bd21d20e8c421806d00d6017c1d383a90b8a3e6481d907502ca034c0a78ebf10da20cc2c3838f19be41dc83787090d8621c27ccc5bd21d20e8c42190c29d7f3afc4d945c5a1863f622dec3a31086031405c806d1f320e9c1d48f9b1f7a3ecc22483f907ca3eec208833d2172446c7df82930b0e0f444d985bd0b8a1f2c33d895710120de43e985671339446e0368f9b1f4718341138fa2a22f43cc15d50b9867a104406280c30afa398c29e84c921720e5a7ccc06f10bf01b47cc822b1f71169643685b510bd16862d286370b4143a603790e922233e9c883c3a91f55440623f814f1f9943a61d1884300de43a4263847f20c93afe33d8ebf1021419683283ab074e419a832d06307524192874c4a521cf007c00981209e8f06240c08f46871719341c550df88aa2ce62878b38a1ab19b472650cd8ca61af266fc2c30522337a862c1811d6d430e0b2847f098d398e3338e62a17f070c47c50b9a5720f3a858c31321ed42be00f8013023142ae0cc91548fe7030c3f950a7a3662022852c1f72421374e6e9867aa137424484bce6b03063a0a848c189030239ba843c4391e713fce3688dec9f07178c1b4412980d601a47c141278252049c8ac4fd58bd61ac23c2c2a70f091fee19b87fa9f8736e415a4fc19136084c4c34f839f023a2403580691d3b052c74e4f81829e05447bb472f8e5e08527a4c01f0026047a7a2c68d018a02e422490df1e83031405c85e508913ce6061806d00d60cac1714ebf8d8a13f42a04e8786661b7c4184e6984423bca732c91b1092071c46c4e6380de01b430085a49cbf160c74248438962210c0dd81c310b1210e47781bd108539761148ebe9cb3043490f4e5784ce0a8a714c10d1c51394e7d18e8704563e52727cd6b243d10e632f84389c9b01bc0368e4b8aa6168a453c6a9114d391e89681309c8b012406c80789c8742e41cc4e3f885a0e623e3c6cd0f8d38f633583d29c7343f410c43d187a217ec2e387968fe313540ba473783321cda1ebc50907ae1fc271bc0d900f538d6214835507b938ce28e867f0b9938c62fa87509c5704340898a3c9c53044c4274e2789ee1a1c156817121a9387630086670799386e32a86749c2b1154708c6710c91383e02591189c17153c2b34e07827e19c42578dfe9ae3186430d8d709bff11741d08cc9093911a631184690ad937f62a9836897330f841b4805b17310fde2f0809f0a3a18a41fb436b86d60ddc0184df99d9a40ac1d3902c9bef084c8194df58aa60e6c2d14df389da434c15a4df18d0a23326f7c4fd104137b633182fe9bd30c3c227c667089d379618783d29bc30c646984ddf804e08626edc6b508d9250e2f089429baf3e0c0c18f289b1314146c44dd3901243cc90f4dcb856e371e36c88130cf1220e2ec88829b87140c27b89369a77023400a8091004e081413f4889913234ec18088889b7f)) (q (ReplayFast.packedGroup 6 0x18d47d84fdf8d1a05f40169133018e4a740d38080910717844414df18d1237c270ec6cd1c3938de0248e368e331b2c38c4fd98c46137a7ebc087011220927d8c5870b4e1eda7b5c1f904c53d7e08482ba928b12242ce493b926624ec25a89448ff316b40fa85df19990026015801704090006951800100121fe27abc1d704393d2632285a29e8b191c1744f41885e06bc361853c9e7b14c441b4f0f80ae0482779d06b20da17248254e8186c6342a73ac66f0aa61672739c1131801395e74081891d291fde0ae848081b303643fb4cdf88ae0f1266bc1a9024526ce324834b0f67156c01845c58ca6443c35e41e583ca09422b3c5e70545100e00d8118871f19b42ce40c58bba159a053c0c5014e0e3c3d983a90b8a01ac20145c5874e0ea403585c51fb11ece062838f00d601a43d980c5014e01a403585c519ad1ece0c48e6c8807062479e420d8a1e0c72062c0c5041a0bec06284a31c520e3a123c6bd211e19e2062c0a7071e100c06282470f651fce375867a8f6706240a480e700da01a42e28e7d1ce2022c20887b31de639ca3d9c3a3136601a403685c51ce201bc740860d087a160c2d090bf130d091e1d180c507f226ca062c403071e029c1d180c5017201a43f987b3048e11241ff8e750746031405c844907fe01a41d281891d011526318862b0939091e0a482470a8a152403483ff19be105c0c48e7e99bf01a466f8d75831239ca66fc0e700da01a40c48e711cae39fa2a4c0c500460f722a3c5470a911ece0538403048e05241c780e700da01a402f80211aea3b547868193066e011466f84d10f6607347738ec5049e09ac0c48e7c9de70a14238c19308e13bbe10083409aeb029c20182470fe605246ba838e9ceb062473c4d7581ce35d272bc1a11cad35d60348d7503263bbc73a80d71de53bbe03680691de60a1476c4e75882233ca6bac06d00d20e9476882291ddd091e0438085018601a400f824702f239ba123c087011602e40348013048e02a41ff8eb899bf1c3c8e447f3814e100c3f9838e8b7b16f42ff47f38746031405c80691cea184466f86af0a8e3d1422487f3080e424266fc0691cea35d43078cdf018601a400f827102f2424273accfd074a33b24d9c0c50172008c0098449096e0e0a201c0a707520e9c1c783a3018a02e44d985470892100c2038f0e9367029c1d483a7071e003c1d180c50172008473a8227136611247a083e51e9217141ff8f570c1a1844724907320ee1ac4208833d0b0e0a4c1e882710b92093c8264f578b8a415a7a4c3a9074e3d247874f5183123d7a7a4c3a3044e0ea40078e690312088c7b0860f19be09b47a749b38046004c25b89b31e1e10f41c14f0f83123daa4d9c0b9002626ca73ac0a707520e9c1c783a3095601b473a8ef783123d62747c1891ea139d606280b9089201b4202903a9caf0a14238c0d719e5083e36686b0841b029c034820f041a3bda107c38f00d208342e281891ce90836069806f20ca0e8c05383a9018a02e40118013041a41ac1fc8470841b029c1d4838f00da40cc1139053044640640358fd101ce00dc02f808b08220cf472b870f02da064c106820f2349395e03690330172017c3d98e572095363e0c9899d81ce47223b8c1a12391171605c8013080a02a2204c3ab1c81091e061801f02f1029e4ce838f0812029c3b882470b8908368c580e702da083426b45c580de08ac0c48f6e848f031405c83a3089201bc2028407048e39041d58e50848f01bc03482470c1e08ac03785c48ee3031405c83a308922674037838f00da06247ab840520720eac81f40a7814e0e3c037806d0ee206247ab4771933a01bc113822304561dc482c826d20391dc6037877119be402a053c99d014e0e3a3b8c0130ee1337e05c82a2881326741c780c300de007c20481791e8d15262a486b08813060406180b9003e004c054850d07fe029c20487e1220910260378069048e363c20440a78172004c0538181018601bc036801f04e605e47ef82231fc526761c7806900de030c00f817921891ece04481d109a116f6359832c8b4b190c18e438f80de01a41c785a51d1e16f403680690f663a347688f0f02ca08a4777860d1e9226742518cde8f6701a400f8013074a1ecc74a4edd898e3afe287845506393a3e2d2838f00de01a477b8ef88b7b16f474744098a921ac42048fd69d530a141458edc99af3a841d28ea8936710f405445a593660eac2d2838f00de419403785bd1f7126ce037838f0b4a418c2de8fb08b4b0e3c0379065071e0e9c1d485a502ca3eca2d2c38f074e0ea48578fb28a37146c2f98716871f0e3c1d180230026031405c847199ae11221c7c9b3003e004c238838f0b4a42e41d48ebe9ef70a4c04b4ebfa1720f9420b806d00d63e6c7bd83f9080a06847dd8f3521ce34ac75f50e7819a022c0368f9b00be00843c491a30dfa4694269828b04a6093c7cf50b980d20f9420b80c300da017c00f8e8507f23a4419e8e950b061c6c3c492b7079e132426a91051d053e9e11e908290bf18dc24e45a593661694034806f10be3a3a4d9c06f217226cc7d34eb38db20aea4d9c3a321720e3c4d980690046004c1c183f91df60f9477f833d00d201b476684170186017c00f85830e361e2495b83cf099213548828eb293670e3c20b83a30046004c85c8383080a01b403583a9220e) (q (ReplayFast.packedGroup 6 0x2a9a977c44d08854bb609f873ca127113484952eb803200bc1c152e9a5d213ec2788c34a5d330dc27a8c649ac719346b152c58d0a4b126a9c8870db20ad4310861b1041313e2268d529553313c2ec85db1551313e62785e115894b9e2d885bb180531a6343868518d14b96153865705914b8e27c84f3191d4b8614d8332a5bf323c2268c749093029c42452dd89f211d296dc4f118d52cee32986570caa2cea96cc4552369221e4098886a2eb45d420652d790321ec4849420f8c9a178c10752d586f24b4e1a383dca5a3438c15b52cf8ca6372a559d2cf0bb2176c55952cf95aa178463052c98896189c96452cd8bc62e6a743ce870d7d4b2e0f982b4a2df17a48b752c9a3360c72963c1dd04014b163418687193d4b0e0f99240a4e31a1c938524b8d96492a59ec6530cae2cf2880d1010c2a18846e55099a132202431291b2a583186c7e15141a28219ea95fc30f0dd54af62f18356999b36e466652bb8cde156c32452b9996a070c5f550f589fa13dc6474e1b857643d470d5101904213b430d9100a56319e40f59140a557178c6fe4c5d8ca6195462e52a98aae07f41f052a797b24a960de92a3894a284a94dc1bb14ad49469288d0aa533426430d9164a52b043450652698bae49a2949c2a722c94a4628184fd18a1313627e8c4ca51f13f42818bb4989b140c626528d838632a2945c50708ae4a2602d805706393bbe2f18eeea50f17642eb8c38a50b13dc27e8c648dd71bac33a512f8bb244ba941c3150f09343e2eb8d0f1c1544be913912f24e549fe2ef85729bb7376c3ec527da16e382a3c7c5c70f1d232608988c8a4f7043c23750858db2421293cc05b070d49de2ed8574a4eb195441052738be2196435e5271889a352a937c2a72326234a936c4f309fe13e4621526b821e45b2934c5db1521499e31d86450b3949966b68474a4c3006410c435387ba0d4c324525f83d60d64826520b8a9a1954905525d854e1974275525b8ae6202490349af86ae0f841be89aea1e30c3c878525789fa31c2132c26503120aea92ac1c31569494e27e8bbea4a336e415d524f83862f2252ac1bb14a9358e3388d62a49b07e48e1d1c32111492e32f83cc9c6717bc7195249822614048b65247838631da922c1f924830a9c15a43f586c617642ba84ed1c2a1a5437483f504b61fc2759ceb30aed48ee28e867f244d48de0f58864a12b175c84a4eef805e006c77752278aa217c42e652258c26315607182a287e71a541f94b91972215da557cc550bbe17745574c559596178462a50958bb617645554263a12a098a777c355068e3bba90ec50109fa140c61b521b80a602a290cc503187d48562818c3ca427070c63a520f854e47a2906c5d70aed482614b8278a40f16a470d52038bb23a062bb85750db21ad474051fb84f209f48fbc05301ba02a28fac5d90bae315a8f8c13f098d47be1878332a3d7044c6b891b8a3d307ac15a51e79776070c62851e3883a45dc1ee51df83ee33328eec41d07b9476e3ac86d90d6a15dc30f84729f6f3edc23951d99772070c62751d7838632928eac1c31899474e089916ca28717648a14b81970211d28b6cd7122d947460898958a39f0d3421283dca39b175c2b951c78d0a153c2eb91c5a16e15a28e1c2a7214d4706342854f0bae38ca4a7c8e30386253a8dec553237719b432451b58d1646d28d8c1c323612ba61538ae8a373450433c51b58cd219228d8c1bb14a146be5f091ad8386329a8d4cbe7234f070c65851a18d9a239a80ec6cb2039467e053892a91b3029c46c4927814e249a8cec0e100f5466e08482b6a333043c912481d8bae20728cac2fb1b4d464632d83150d7d463e1aa929ca31b1a142a88655232642ba8c4d0e10f1546163448d54a2ff0c4c4de90d70f1545f690f90f513793f6640c85d10f623f628bdd29d22ef0d541a3836883cf079c0ec83e0a2eb10c494e5171a1c61afa8b7c3731bf944c60d29130a2db19e48b5c80921e648847405165a14e19ea8b0c8090cf53e662b984ed1012434c7cc8674a2bf154c8a85157896204728aacb8108e5454e0338096a2a319842ce51478ea20ad28a1c5510ba1450688b8808a27b1184324513b8c86127289cc46102862bea89bc6430286041a89ac1432257118408351298a2a3f6a893c05b0409448e0e18c72a243175c5e94b9b8c962e6a88fc01b0409446e41290e12421209e4138678a22315442f885d2a0df41bc844510f86fa3eb60ff83409f533e947d686bb1f51441e3b49101a1a60ada874c653103d174634285d09fc718dc7f150e786261c42862c6830ae620244de50bf8ca6426285cc6630c9142be4048674a0cb044c15d5063837a283282bc113209b11d481ccd6b0575244e0538912a03b197c1e34fe38aa637fa7d8cb890be22e3a70ac6850bae3852740cfb708dd21e634488789c2b153c2e84cb7822632da6fbc6831b33194c4104d93a38219ea1e8c41507a10fde28183f686a3123c1a84cd18cb63342453c6a5114d36462d88df69a3b019468e4133834204ca191c28d06451fc62eb8e80833b06743f84d818c9e3852693c4191a4d25d627889748e5b0a34396472b83461caa393c28f0e4d1c6e033871a9a17175c6854d7f862a1c1a3a7c1af0ea505b6031816c89a703342694635810e1a340458d93218236440448d8123fa35fc3a78d990c7a) (ReplayFast.packedGroup 6 0x214c9b38987017201bc036801311de017c151887b08760a6c49c80ab20b6409c82c8e190bc23d842f785850ae60fa44c5405f90a64d9c4c386550cea204c36f880f0c5a23bc42c86b321e620d4036806b00d2017c2f3889b0bde262c2a8858b0b123f04108866b117a2534176830f0d860ccc14e82271e32065c20b87d104852536322921103d607dc1f089829137179c4299367130e1954339867510261b7c47786cd00da184c14b889b05e64d7a44dd1ef1c7921664299367132e21642898fdb1f4623ba42cc853130e1954053891b0ce601b4257885905f24d7a42cc0a7123612844a6806b00de12bc42c8afb08ba46644b24853913616dc429489b80de01b42d08e630bde265c384830f2802226c18a88eea80301bc036806b0cde4f4432282eca7ff1bdc03a505b80de01b482d90590b0e409a9fec5e306ea37f29fdc59904350c8e0cd83229b1f052c6c7534d8bae4d32990c5d72641083e345820ea50b1404942510f8bda443a705c5d71c152bc62f48af09d3b141474e52a98bd64aa29e3c683278d4fe68608080824f018c0934735852a1cd28c1c06323051cc60438730a157021c85553f78bc64fd699a844ea7e7044c90f53f185524fbe0868dca8c0b1814064452b8a561f1a9f6c04f22314fae046809308194fa6047809307754f9e0a182e8a7cb41549c753e3873e180c1c753e18c7218ec08353df86f20da29eec55506e20da29edc35707c215541c1527189e649c29eccbab0be22eb29ebc6450c6e0b9a2cbc5970c914f562268472a7a70c4c4ec53d18cde168a0f3c1e704a14e769ce8beaa79f155c974530d8ce24c329e6c25104fd4f2e11e8878a2e30c4c8b8921084c308f41304f818b622eaa74ec523106d3a267c08e9d1d1145162dd8d929c6338c42e741c583de45140e245cd85524eea1f4c3e90b994f2625582faa73707cc9cd53c78d121a145cf53c586e2116418e50e58c3643929e1c5e10bb62ee29e0c23b0f1544f6336913ca77f0c4c97053a781264e9a9dec6a30c254ed634693b4a7770c4c18353b9816e0a8a9dbc2e525da0bea9dad0551c23117470853b380fa0f0a777ceef07b94ec611e8304a75f178c955910b10c94eb69c39389a712184a9d5d389270d4ea602d8368a32f4e241515145a28a465c12b81e8a62f19140ed9316834b069407e8146902f00ac40b53a7868e00c29d1d3a3190d4e961098c708dc7001437153a3998630cc631862919414a7e94f8080a7430b940af82eca73f086c87d442b88560e62414c65b10514e765d08311167d4e6e9708cd324211cfe920873f10514e1e9c386129abf194c6af90eea6ff19bc82a8648a6db4db49bf5399a3862c429cbc31315b54e562e483d0985b16c4616539383e648429c8cbc706262de29c7c67122794e3659d8820a0ab0abc82a474d80aa1d32168c2d10c914e2e24984870c914e2605e8606a70f108c2245055856200c281bc42108913c2682a8f09044e40da98ac6532629091e3298246a70b48442ec8754a7071864236538185f603c29bfcb4f06322bfa7d8cfb1171518a62ec8628a6fb3bfc829822720654dee1b593798ce2118415886488e7b3d0429e81ad0e7943ee33890faa6ef48445bd4b199632131a9bac31306094dce1888a00a6e30acc1a5400180ce00029b7cb4506322bca9b6c31506262baa9b5c14515f54d665e7851517b103ee07c80fb0c914c1e98382fe9dd74d64811822b1dd54626908831323114da615482a715c54d9e2d88986a6cb24149b1c5b111f14d866ca89bca1c7438c8c8535f9322226c6c88986a6bb084c865535b842632b2294c529028a12723c2c3110f094d6611482331d994d5e23183dc87fb0ff43585355889a13cc98553538cda167a9a8c5b516214d3e17d82e8a007400c80d85c9202d4d362a785cca69719bc2cf53498d061a14642534386c64d0a9a3c5271c394d1617882fea6174c2c40c534386c22fe29a0c36306c22fba99fc4c305e14cf66818df7166d4b5e34284f525ad4b069608568a67719b432487b38ab21eca99cc36d06394c962ef9324904f194c4134d0b9f86342a992c1f9264a13b297fc51325fd4c9637490d305760ad40848625264a0c72569c5df0bae2b4a8b0c4f91aa615cc938856322c14cde36683c6a66b1b343008e1d0f3e184a1e9c6cd07a54cce3668e3ca4df195c93753318bbe175c55c50dd8d9a4372997d30b0ea10fd634283f4a65b0bc421c532b8da21984994c2ef05fd0fd61e483f4888718642215327821e3a02992c3590ad9438e8719240a64717945cd53218a9e173a98fc1f71b1549f6342927ca63b0d849194d8ba48236e46c5531b9f86362a649c6870d0a324a84ac2130b1537ce0fc8df287e30f241f84aafa12a2aba85bc685216e1fc298cc2a71ad94c5e1b4805b040149de3429276a62b19e484786bea62717bc289924aa62317bc1878718a61f109c959530d88be1922985c7b109b5311e3438685188d4c26289830f20394c1e26282f09adb043c6b687caa217016c8858382a60b1a0c3428cc2a60711743245301884e0f7297fc5ef07994bf608787ca8687154c1a152fb87360e3a97cc4db25ef144c1e352f58bc62192974c5e307c149b693692e88c5311341e4835d08da0fc431487aaa5e7144c70e52378bc648da978d0cf0cf12a9e55385e10bb22ae2553cc3d0bb6)))) (q (q (ReplayFast.packedGroup 6 0x23ca2d88d71d1634e4093807d1006026c74b8e6d1d363a9c75284d5082e0cf400583cf07ca0f9c75083b90709002e14683010f2e1e5409792430e3e1c2c0ce809900161cb204dc8d71d1634e4093819f0afa019c049808d0106024404d8f171cfe3ba4208828d015a0e568d180cf234902b60498f17067a10441cb409b8afa024c01480150122023c20b809b1d723b9c180828d015a0e5c1ca833707463c340b7c4a3070d02b604780931d7203b40488ee7011a39f43c4878d235642ec67587711d8a05bc0a48714813715f4046808f0e361e248b380ad013639bc18080ed033902b638d878d0af642ec20b819f0122023c75780ed09aa1cdc05683190a41026e2be871b2346105c0cf80670106023c146809b234a03447588ddf0c1a1682093c57d012602340418091011e39dc7828eb51dc201f474f809b1e0d01f62a28093018200a494f80bf016e023c03e853d0a1212b4224409b833203b419e841109aa04cc38d83d50f121e348b392b7217606741e791c9047e090404d809d024d3a2e33088a891af198445482ef1d16235ca2c88c3107e22b42dc88b1097e071c45f5459802a009c1028091011e0c4ca2c88f691af005401382050122023c4d688d728b307dca2c4e8b811a39dc012801503120464745545b934e00540488027011e234410281f71d86516675583011d7945e618a8ef49dbf3b7c2274efba37e20d276fd1790872270404980911dbe3bec30085c91e0102b6048808f1d5e3ba438d80ad033945e6300802722f21682781c3011e0539ee0478eb7011a060c73d54578b5a269aa2ac91112f53c5622e82fc9da73c542c08ed29e27024477280931e263c542e489c122be26c24d7c5e9135d514e017802d0565169628783790b4a2bc2a28c6850bb2140c2b9531f8bae4c7aa27c4fd0a022dca7b9c02d08c620547b983a0a89b1a4c9f2c5b727c905ee345817aa89713dc27e8b7ca89313f427b8bca9f5b17ac1bf8fac81b709fc06d80a88eb714c43ad42ab8556042c15b544789fa15caa22c26924014fee0eb93faa8871774556544185e638b2a1fc40110191e1e02d8787070d50f60fb81f3158150ee31282b4a873062468f4d098312346a160c1891a110766326804d040a076410186a90d4a38dc160827ca15f044c52142998532261a229c5df215d004619d8453002150de0898bfea86b10041c45433880a2032a18c64b0c9e044c603527d8bae49f2a17c6050e8d50b629c87c6a857044c63a474b8c9a193c3a554298cde0bb2a13c49d094238faa12c2a9047a0c2aa11c1f726c1425632e9094a80f178c36594070c2550868198fd10586417a11dc31121060ccc11d9208a83f140485a541d8d124282a0dc1091ba5506640a941799ae0e826f2c5ef1bc942be0fc8aac96ff2dfc85754158872504ea0984890b41504e1698e38a8231804333940f87361672a06c44f281a27441878a0b273627daa06c05f10ba179c9fa53e583ee2ab2813c5eb07c13ffe9f280308fa319a429d83c68ddf0c6432b85b10fa21bbc4de47d184261f42419cfff10663b1a7ffcfff044e088c8074fff9ffe08b48134ea380c23a8a33ec67d05f53a8e03180671d45502e11782211db120160eb8804a813193c34685070d61501e925879f0e31420628a90cca0f71aac357827ca0f34a7c1a38080860b0c641568304a0bb17a41ab4f4383123d0a79fc18903023cfa829d05d0b0640a2055c65d042602aa35ec6bd2032414c11090328d7b1af4117822520451af680382291ff9110e28a908d0f62110c35e50438a0215ca820d03d208241e42c39080a07b41ec81e857f208541ee2c1858120f534360c081891a193dfe7bf8f22a80b044c45b4f7f83063dfa7a1c1811e85500e79a81831f1550060fb81f314e54ebe02692c6a6e3377c0644039807201d27c9c21f04360b6487e429185220a347c953679fbe06529afc33d08220e4a969c41d25a5488e00b9222a5ef0ab41834f73835205e2741cf73029e3a0a960d0e1060d488e0168384a42f00bc01693708faf03843eb51f98bd60da20efc1df043147be025811e9f47038c1da807a8f1f1e3c5ed81bd14291e3e0e181bb14b117ee2bf83970f1e17ea166c06300ca0b323bcc2cd1f46018c3bc51998a0a14941e250998a0e3cf282dc10922f92ab6556861725812ab684c867494f7484453d4aaba0b62ac42d885b70b762ab45558a9706ef0e6c336855325560ddc97a505b894612b482d437786ee47e42d1505b952e16cc2dc8aad275e2aaa82cc559073a168a7e0c643078a0eec1aa93009f470b24166819f23913dd627b85729e3346fc1834efd80b64e9a39fc65b0e7d38f62c3858120cd386665d85dd18bd337e19e841100ce022c0cc870b242e04bc8d583cf02e20a7a4cbc339008e13924c8c1a11339262e0708069035e132a4c3c411067a0e421edc0dd083a0ffc054801b07b5260e0a8814f1ee921ee43d877a92cb141c66f494d861e4bda49cc4f922d9246e15492ce91df198c48248bd862220d244dcfcf029e3bf243dc6c1106921660898db090a70a9c9f7483585520c1a3e8c2ad0591162e0b5870c8b0b140423a44eb8c8a18dc17443e98d120aa42754211a1e61a2415484eb0ae613bc964405f80be264405384ad123502e6911867481570ab418882c880bf214c4c3865526ce42bc3f280a71236) (ReplayFast.packedGroup 6 0x23401280150122009c04780d1003a1994115816f02c236fc2b386d104fe0bfc10282ef0232067c11f88511efd08fe115801d0cca02dc0b781611b7e1b4417f82ef002a009408c8567004e0244046827f040a067c6b38e4b0c16023c48884b9047e05c41d48918833f009c0cf821a82c3007405b82a3046208cc0308093011a020c00a8091004e023c1008161200e40347ee900b1e96400410d82d705a6104419e83a9019a15f47e290090726066414686e682df08c4119801d0cca02dc00a8091004e023c35182ff05de05bc17582a3040205847ee900105a60c0480442eb8cca1a8c17f82ef046608ac197826d05d600540128119011a023c423810d1efe0b5c4c1432f802a009408c8231011a023c1758847021a36b47be42eb802a009408c808d011e08fc1d481bb095a212a0b7c8ad037620fa00ec22b1fe6007405f80c1016e4dc4046808f05e205941ea4161816e005401382a30402049e115823304623fea068c8d1001608c411980ad121248443a890f3237e1dec0688127106a439c18787c31389049e180833281a3462488d89c502e236244bd40ad932a070c4844099a346261a005c0270132002c1e7821b1be2049c4db88d10b6624b422080ad02c21af40f589c108764a449c28946815b026400583cf024e26dc2d9892d11a22704013821b01260234048808f02de034421d823d0452502c4a388851daa0bac1e4907b015a3b3c4bd832f0d860f0a1e7c00b01320f3c093c665024e1b4417f82ef08ee23f40dd886688ef00540128119004e086c23b460b918e16cc25688b0879f23441e7860b05f50f3e14b800b12120f3c4db80270436023c390902d1fd60894180878324211c862bf85830e3b183481a460b801626dc013821b02c20594305471b83d6365a305c00b136e11de046808f2122397c11f4161816e02340478161047e160c1eacd6703023dfa1e7c00b136e009c10d80b7012205bc6d2901f0b06412204dd1872421002e00580991cea154c9e8809b033f183473a409b813619bc04680250122023c2f192ab25ea18040f5888f04fa1a8c34e832f05fe374417782cf1ac611dc0cf432f817e0cac04688d1138a242418990e7030639da0cfc851212d026e88492aa8133002c04c809b065e361432680c1017e007405b801500f64dc48b78e4b0b42198433388a5138223449828947033e178c97a860b055a176408482a304da1ac427790b4865f030405f801d016e0c9c9b88e4b089e198445282f3121245e44e2416f9dca160c764409b80160f3c060832f0da20f5432f809b0c0e05bc78943d5811a023c17f82f102ca426a1e7c0b7002a01ec8b484c5065f0bcc05f8327004e0874452890911a226dc1889052847f3d1c7c34099813a0262068cef10b063b2a04ec0bf064d02660058093011a020c048808f065e026441c88a5138224240ab88d107aa0c4475a8ee11cee3c147768e9f047e08f412080d108220cf40cc80ed19be02748ac409980160cbc0138099079e087447e88ad07aa160c1758ece8133026438d901d0a8a070c45f471b801603041e786070da217ee2f1861282df03043038027043a05bc769409980160cbc1ca83d501320f3e2f183ce813302640b789b087ab02440478ee51e063ada0b7c58302dd0f3e2a986610b464474432439589624cb2197c127121222944688311003a02fc06080b726e20cbc4db82f320a50cbe05b801522d2007405f80c126e2154c2d1866702c6067a191c63b1e91067e45280bf065e055c44488d0824f02dc00a807b098a45a2005c127001505d6a2a8960824f02dc00a83bf00f5002e0ba8127001639ec1ca819f28ad0bae048808f1d920c04756419f8afe160c35982bd011a00540488027011e10e410d82051d763b247568e711db6073c12d819f1d9e0c8c175872c833f1acc16a86c31d32067c76b4395802a0244013808f133e231c47e821b040a07dc9088eab1d7a3aec879830104521e020bac00b017e05d44dd88c7065623f41898015004e086c1028ecf044a3b0a0bac00b1cf6160c2d680bf004e26b4461832b11ee0c4c10d8ece825f397475d4127801639ec093816f0b0626dc09780c10c0d05be0608607004e08740498ed5012205d2093c027043a024c048812702de3b540bac0ad1db615fc4d8416f8b0626dc097c583012600a400a8091095a128c4918387074a3b8c7868f110516104419e85c90bf5049e0938583133e26dc256816e824f009c10e8127025e26da0b7c5b9124504be0148015095a128c4918387074a3b42093c027043a049c0ab8e98824f009c10e86b3033e3b5c36180911d92023c7568ecf06020a340cc80ed01263b54208808d1ce2019c0418127025e0e8c1ca8986825f00a400a812f0b560e944d3816f1da104be49688930962128c4259319122d049e0498ed5067a10440478ead005200540ba871d0e42468c0978126833f023c756819901263b5419e84110052005426a85210f821efc8d192b7024f0e441e783a3074a0f941c28ed0813719a4013821d017e0cb404c88a31362270c466858306323b3a04cc157004e087406080910c0e026404d80ad0b0622844dd8319118d02b676485c91db5026e77085c91e150266013821d01263c147528ed5207a0b0c450400b9dbe002c05f832a80fb11fc1c3400b9dbe39ec0338093011a020c01480150122)) (q (ReplayFast.packedGroup 6 0x18342cf843d00b6131c43dc87b04fd0fb60a4818f027a220c09883ed1a520eac6634883999e0eac6b943ed80821934325864f04a61c3c37e887f07de0fb41ae835f18f616ec6628d9291031c3c37e825307ca21fe06780a090f7077c15e818f029221bc255877707ca21fc3a580591996341443d8d2e90ff347c6768d6910f7134c400813090df06246888231198d04f61d182a10bce1aa471b81d904fe01ec00d801500fe18bc315860d0e261f3409e859f03be21ae03d8017009638dc315863302ea0b9c68c8d0d1a81219e02a874a90c7218c80c903304463bfa431c8630456089476048639ffa08c47664857a67e0bfa426ceeb26f920e69e989da8d7b0f3c41c8e571dee089c35e4839907208ac1198e8e907335d411481891ce120ce3cb81269007037420390368f830c4c18a8ae28f7f14f40cf80c88f5b192c7c9479782ce1f5a3c4c4b105e10f3e72983cf1d2a089c7cd472d820605e235ec1891ec10f3e1e782291d0904be368866305fe128c0b2811c824f20cc35e8127025d1c8610d82ec8e370c549cb46d7964a2dec1888bc88d7b20cc1178231044a3b2a305c665265105d606f816700fd05be0c48fb88237037c027807a81a314042818c3a80171e2400588c702de05d412980af802a009c08d400b82de094c0ba8789002a009c005811b11f9002e05b816f04a60a8c00581750f1202bc2dd829b0d7a182c49489b10876199c06889c306265072305c687012602442ed823d0aee411436b83c904c248dc3d6416f801605d43c480af0b7605bc46686bd0d0e22c4463872d255622cc1ac83750bb215d435a860a82df002c2dd878902ea02bc0b7871b0bb21c843cb87ad924610ec4a0479785524bd433381eb24221d448df8171277624c421d89488e3724044d892f50cce07ac4e1817121cd05be0ba80af0d7a1e24343816f0e3626c20b7c78902ea1e5c33388fd001602bc2dd86bd0f121a1c0498091004e023c10d8881124610ec4a08d9702de0f24112902106023f923cbc0af0d7a1e240ba8687017e0cac3cb89bb0e371c6c97a4797815e002c2dd86bd0d0e20648df87b10ae620ac3c481750ca605c43cb87ad11fa236c9fe88e48f5b024c047831306121afc2e48ff08f2f424c40d872106260c242e486be8f2b176496b47898b62002a333c5530c02387433389448f0711548dd4175801616dc0ba46bd89921af20bac8f7118600540138205015e02340488175273621fc13b829702e221ec199472d916245bc463472191ba23f48b788da8c1722dca0293d482eb05d4005830f0626113c2db89ac815f009400a80af0242002c4888721122202bc084860b126e1af44bc86850bb21cb40f58eb28e5b178c488800b25ea0d5c4b983750e59182e00583f3087625b42da8918815f02bc005860b0e4316dc4b6460b815e182c25289790d7a1c844a5472d8b5e2462057c0af0e591c860898720815f02bc00589110dce474c00585b112b502be48892f503d61e0c34286e7113202bc39085c30226365c45b47838016244437391eb12bd1cb6488800b0e5a044c3c4472d8e5a02bc44c89110dce002c2e185c90f061e262db89548f071a14049808f208615d441586b51a9e351c22e8e9d0a120bf428990cd129226b44cd836325b91e06089941e87e717a41f9472d801616dc4d146e78a02140c27e8935087a2542305c60b011e13bc0498d4d0d7b13f427b8dc3087a25a2305c00b004a00543738911023202bc35e860b0bca0fcc21d88630b6a212a35ec6e7093e005401281190d7a06f44c746bd821a1af4005460b90ae21341e4886a815f024c046808f015e1eb430547218c1622642f186850b8615d485a84ed0d6a189c15490d3057607ac1ab835908e622da373c00b10a21b9c8b6895e8dcf0054012811f10a21af630588990b864402305c093011a023c0578f888acf4aac92f92f488ef043488043f38a1e0de49f543d5917622cc1e488cc865f0cbc49e84f1126d0cbe27a84fb12d10bae1548d6c82eb3674005411b84024bd2068c94311062aaa00ec2fb05cd002e00e800b10de05d40de89948017129400e817500162584068832f0236002c21d80c1005238741cc411b938200a40128015004e046c4a3899505d6351c4bd42eb89f218a4175432f8912002a08dc4af1c85034600e800b02ea046c068419f8d1a030405f8093011e4eca08dc4890126023c78a40d1938226544e280c1017e25ec29e89610a2a1a0c049808f01a223440b88ff90b864d52068c08d004a0054048808f1fce3d6c0c381211f3900760058029004a0054013801d095a390a00ec4b1094619844548175002a009408d88511132067c05b8079017e002c049808d0106023c17882bd0922122470e832b10060cbc069801d1e3a3cc47998f2b19ee053c209828d2305007605f832b011e1e3c0c18f85003a0344189883e879f08ac1198f94865f02340479096833f0e6c0054175895210f44a3819f09fe13d40ba419f833e221421e89471382023c74e897b0792176404f83f324ed067e21e8947033e270404793471d3a271448485d912f613d4468831302dd0bae1cd892c847f08642cf419f801600a400a8027004a1104721416f8d120234048941d1b2e0a5c0f5827682c3053c7e5414d829a3e92068c07102a23a0a00ec847004a00540478119021a3a0a005c00b016e) (q (ReplayFast.packedGroup 6 0x124437823e816702cc01c862f0c561aa42f3860d01d212442ce83ed043e1fdc16b8ce481d304ec05980390c5618cc15080e9076604dc0b6823f1f4609a467e82e702ca04f20b6c62b076618cc325801904320b9c17d816702ca33f409ec2c1199504de036841f027a0ecc01c82a1026e006410c82d310d60ecc019818f00720a844568ccf02d20524255813100a2219c3bb41379f4609a41698ce481d31834059806d007218bc31586330d5218c415085e70b3a34b41f68d370436087c0468019039608fc07482e70f3e1272074c16702ca333c6788ea319aa337466580430112039c0b6870f09a20cdc19e8ced026e33d2059c039016633641128dcc816703a40598039115a099e09f8268816703a415080b302ba08942408266844b192c1e840e981d200e4325822505f60f7c663818902ca332a1efc64b01d208941e8c16705f5089601c812b0c5618cc32782e904d2346c0c48d41026b058c8f740e984de00e407483bf1c6d03a666a822519f900e609a864b05f6057c01c80e9046235ca01cc0d301d2192c09a82f305f60af40a481930276391c01c4135826a03a21d6c34706710d6e066880a86730f7498083df018e05e41e242c18c9a193ca1885b71ce504de02a864d0c9e04da074c0d301d1076602c8120826f0d1ca1a40e981d204ec306862f0c56179c09b857d0b3e1674036841f027a0ecc0ec42679a1221ea0ecc18f03b245240eb911d0ffe0af40a2803300ae224c03a86f322e60b0409882671ad10b0669481891aa1099e93186f322e604c41608d2e83b3063c6de8daf03b2077c15e81451aae053c098912d24c507666e0864d0d52193c13f8d9f051e229c6db83390b92308c602836307a104de09d860d00c21934325813700da34b410d8d371b7a370401781cb1b3e07643e68db30afe0eb20ecc60d1b820a3c0448253087610d48ee813d1b6e063c2e4841523c904de074813b0c1a07648a4826711320d6c09b802100261ffa1adc7cd06b639244518e671bc637ec72882bd066e106439385870e750d6e326864b06b60eb661585b7184104de30680e903b2099c8a4889900c2094c21d843507ba04f40c781371c92399c6948e5b1bc600ec1f384151ef504de09b822b1bcd04de09b822b1baa344c6e28ddd051e0ce41f39394826f0ecc1ad40e98c1a1934317862b0c9e04dc1c083ad0b3a03a410d912703b336f41158d9a81d31934327801901d104f632686a90542179c95692b5011a357209bc13b0bce094c1f2843b080a1d2c1338dbd1a2200d426986ff0dee04f2095c64b02561b14095864f026e052408e4137826e04ac07a864d0012369c07b8d8701a635840728743110504ae09b864b02560bec32680091b4e192c17d8135846238b2095c13700e2193400480e50c960524440818f026a05a417982bd0dc234d46ab80370256034c85d86f902760762370c02b110218cc3188135020e069c315864b026e01c40b482f305da086c2be82bd03520524072860d02761b8437980d300711b860c791730dc204ac6bb8d650e6a35ba441c13b0071220600f80250c5618c438986b70272127243dc64b05f6350209bc2a1002e08fc09b801710df12bc03d435b86b616042c18e5486b7379c2bf8dd8826f1934004802b19aa183467e813706b6086c1128cd886b718bc315940e826f03941508017047e09a409b8ccf02920af409d8193025642ec67e80630c9a002466a802d0c9e0e1c67680470ac6300448f81ed09ca265c1ad8cf517e60ffc433c881198d09a632582f319c908fe8b488ac83b3054403a413d8c9601d40a48231232904ee0ec813d047e0e8c317862b0c661aa42f3860d0b3a04ec7248e41075233b40ba87d71c6e05741f682e8827718bc09e862b0c1a16740ec823f07461934354864b0c9e0a842f38e69070244242188405087a09a417d83ed0e96024495a813b074618ac319864b0c9e18c4176879f16311d2e32686a90c9e09fc44c927887db34dc696827e84d3389471683a919c908fe32582f31146389471183a92212339209ec1d9074618bc315864b0c1a04f41798e230e9642a400c823e827b07641d188a104d2002c389860d027a07641d1862f0c561aa415085e704a60fb467688ad0e9642a409f805b10f6167a1f6c26900161c4c134818f057a04f40ec83a3028a224c4378889026109a60ec83a30d52179c724874b10ce006402d93cc83b3192c0ec807100c20e9c1d58e5111460af41f682fb02be05944418d5101ce05b40c490bb1a5209a41378dfb1b7a229c04481cf132e396a1f6c1d9075638b20ecc3a30c5e18ac31986a90542179c1f68cfd114618340ec8e3700fe04f42ce827f1a6e05d40ae82e887db192c1d283ed05e6389409e8ce487db0e941d1862f0c5618cc35485e707da33c43eb860d0f2e076471b815d0b3a0ba469b827e87db0af4005813d0c1a1c4c45488ad02760fb2456c64b05f63392454cd010c9a192c134826f19ba33542b188a719ea17242dd8cba914f0ffc8e748a38c965102450c8671c6e09bc6d78ced0462392244cc02f0036229a437cd690e96219c02d805910de34ba449c64b0292053c17d8d60911304f41d18253112622241378867046236ba449c70f0dfa1934325864f09a6140c2dc85bb0462415c63d48898c9a18bc31586a90c96193c15085e704a6347c85483810e96) (ReplayFast.packedGroup 6 0x3cbc0ce8f1f0002103c20b84111e663cc4271929c8003001479980cb01fa3c7400f802500061084064819301c239ac0a780051e66067478f83b71e5e03f478e815b01ca33cc000808b074e3cc479684e32145032e00f80250006032c26540058056001479186e1000a3c8c07e8f1d0342056c07281330dba02248fe8f24826700ac099857d0435001607e8f1d000a0b0c1498f2a800b0edc79782351e6e161c07e8f1d0342056c0728133000a1b72149c19d1e3e0af466d423585260e4c793823501fa3c740d0815b01ca33cc36e814f057a0b0c735849b1e550e4e07e8f1d03420edc797806302b6039400b80d7044e39ac1498cf30e1605243c8839322310a4e0158089072d06760ce801f004a000c2e5829308463cda0cec2931e6e108c79380d701fa3c740cc815b010e018c2cb870b0be60674791841905863cac15e82931e6e000c3a98f33065a03f478e8199005a1acc29084c909aa1b8a2cbc0fd1e3a0674791841905863cac15e82931e6e0edc7978003082e1d4c79944199e4e067479183b71e5e106479585970dfe1c9a2cbcf2701ae165a20cc0d7033a3c8c07e8f1d0e52007c0128003081e0324070872685270edc797819d1e46161c07e8f1d00060a4c20c86b70265106607e8f1d033a3c8c38982c31e560edc79784190332056c04380632452171c1498587000616f2389c3b70e263cba149c3b71e5e10640ce8f230b0e03f478e8199010e056c07282bd0dba04ce1db8f2f01fa3c74072801f004a000c06580c90842107479981331e6106760b5829301fa00ac0ce821c85270a4c79a47138832165e07e8f1d010e0664072815b0db90a4e00f802500060a4c207859701910a4e07e83b702d61c4c11a8f1d0332021c031815b048642ec14987368e274f84933859d0c86041a35bc2c3064e3caa1dbc41f002e0edc35b919d1cd51ade35b8f27005a0edc230839901fa3c742448f33029e035c07e8f1d02b6341c68282271e46166c2cc81031e6e3c7c20d90aa876f0edc73586b70203040479346b7804a000c389429380561b820cec2b1225504e60698e6a820308cc79a40fd81fa3cac3d38f2881fb03f478f80e5005604e4080871f052610bc214819d1e650a4e1498f23004a1adc79a46e3a53a3cc235bc003045208ac793886b1cd50676798819d06020e5a080c02d01fe040409c80fd1e3e066c043815b05263c8c03282350486009400f8003081e03243718f330d6e03847938727844e39aa371cd071a0a105c7978595076638fa11ac01f004a000c06591ca827303f478f82931e46007c01280031e6e04e406580c9083e108420e8f2f1e663cc426a8234872f094479242359a5608d439541399e6e03f478f819b05263c8c032808702b61b8c8d291a30272124479783971a4e3cb41d193ed10f639aa371c0ff01fa106c20c8f33218e3cba149c74b0525166e2c9859b0c91165e07180e11e4e08cc7354293805608620adc2930056086414985971e6e0a540ad459788460a4c00f80250056000c06482511e4a0a34795888310dd16462c8859685273c8c00f82931e6e000c21188388af710a4692449b80d2000c06f87270c0a0cb21c9c3a3077a3cd43b08f2c8007000c79383931cd60efc3fa40039e6a000c1148f2287273cd4001833d84563c8a0adc73b1e55000e05d83931e3a0cf4001849b043200640ad916889370e4c405433d87263c7405d8149067a39ac8b480190e96086219ec3931e3a3ca419e82d722390e4e2ff8e6b029e000e79a8e6b04623c84794911d05ae0b4c0018f1c867b220479042358af61e32001ce6b01a63cac0c780c3017e341c68282351e6e08c47908f2903ae447469693fb05b20b3c15e857d0b223cbc32483a9067a3ccc0d48f1f19ee126c699871721763cb43c886f9069601d423280030726104467d42359cd6034c11a8f1f03523ccc20d88891e56063c06180bf00c2341c68282311e423ca40eb911d067a34b415e82d9059e3cbc2c98649020a0d2c79692631a661b8c379433d81a6063c1d4841700020a541438f370c1a3c9a11ac8891cd60cf47978419046a08c40eb8f20867b04940b581b11a0e341419e80ed111239ac11a84151e621cbc1a6818f0186002c7358d071a0a447415e8d331e5a016c85493a720aa164c9c7423581da021c0c78234911339ac14782891e4a3c9c8a5872f84623c82370c2bd043117fe3cb8f28800f1b842ff4005800a001c3974215842a44fc39b488391020384735488184623cd243dc3a91e6921be79490eb1e4121ae03480df0191219e044828d234920e6142828b1e4e4abc792434b869633ba405cf2905ae3c723fac1751e511bfe20b86ff1e651d2e16b8f288e87498403d473b85a63ca239ac3f925a51c9e0058f348dff1044798809313151b862bd87f482b7056c79443978b0e0cdc20c83968d8b2bb441a457fa5c2334c96544d3a85a032224cc455284d123e7a18dd687db2f041898b7487bf2cdc5f18311172d0f461e88af906322d2a1e8c31506262b920b6c48f02d90cf624a849921f90b061349373142909a641c89ea847f4db49ce416d890a192209ec4ad027712bc17d41378072453209ac113178d04ae0898a4481d341544dc40b3821a044c4e640498d9a1f4201cc0390256193c05982bd04d204d432580b3057a0bcc6a08d0901660af401c82690542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc5ce8c830552044c12e82b706b20fbc3ac8f830d023f040b588fa936f0c4c41349b5893a0ebc1b449ad88ba14c479e8669078e46d40d3872c933b268c6ff47ad84ea0002286c50d0bba17643d6899c934f044c5e047ad8a1a1174258811d0bba38ac1f284ad0702198c35182ff0e761eb47d989a704da05d47c782311d19269e7d98fa10fae08cc74647ad8d460bfc1f286a90d3a1ab41f7800101b209c41e786130f5a0b3c2c849a3891a1fa441b43dfa49231f21e8c3d107bd267e9248c24933b32ec4cdd24918f11436357850c932f05ac56e450d87ca127c252850d0f1e265622e8531213219a444f87e9239e1272286c4a3094a127c2ee89950ca6265c2868513106e05ac2ee90ef10121b044cd85cd037a27e24cdc5dd20c5265e5c393f114a11436349850c932b2f8465381c714bd263e5ba92491729260e31d86331305163e322806f070a4e9c0ed83e08a7314e42c7498b8c76260e320864703c91bfe37f83ba8af7045408b803086ab0d542bd4981832649623c1c64f0f050f661ec8f7284c3176c130497d8b6e508a4bdc22d281524d649a844e91f7140447d4803844e34821c9c66d07251d0e06f87428a87150c40149798a1e4ce20e2d163038925ce3369058913f141c44f449b877e126a4b7c669285925b606e943292b71a1c7ec49558bce4f324a5c5d726351cf6217873c87eb13cc1fa49498d0e45824a2c5dd216d250e28091ea9283140465b493d8bae362a49bc5df1ed524d6731933492631a3470845298ce214a2314c4f30c5124a62798c4e92470abc95d451b8a36267248fc05721d9240602a834708020e1231cc6391e8923f60d186bb224923de0de81c31421237627d836316fd236e2db8c7891af086c696855707c114d629a87c68a1b433c877417b8a1a05ea468c4f702e24c2a466c64d1fa90dee327837a918f0de49554585822616120b0c1611de9230e7e9814f1e0122ee2eb85df152522de0898bc886a7192c3318352916703fc15948ad84a209da454c08923c901f602c807c914f0aa415c48a38cca113c300843905a6167a450c47f0239226609c82e891273f240a78ecc867b153419e48898cae19da441c319150922060fb886e90f71a24156919290df14742bb85fd0db220e2435c5df03f21f4c8798839a87615a2405c4b1095a27ba3fdca67094a320a3fac82b21e61b0490f818127751e9e6ca90ee8ec32f1c3058a068ea713e4410474b89f24c9a39dc78905e51cbe53f88348e53191415882af06d63e0a393c64d221e4ed238fc37320b91c4e2d48655236d0b0621382c08dff05e40be81a907411b8e089810d147d1b8628090568d6f4e0c33c45ff864e0f1a2e7c31106322ec22e5c3690aaa45d22e3c5dd0bb232f22cbd4171a991486290850b0946129465a81bd14d514862858521196612940de8a688a4314842cb84a1094a289a2cbc50f0b2e13bc2ec84768b7b16dc613459789422fea290c50f0a16148462984a5037a28da290c507258a1764277914487a719a41e94517a6da2cfa269cb59160e22f45d3440383ee100c15d44cb895a128c5cc449b82c6383a249c04d2231121e3448820883f06bc227441983ee0aa48db440f8bca1b5428b437b8daa26d219ec36301890b661bd820c84d309a416c86551916113c13482d912d21954645805f081e0cf432b8269164e0b64192896900be19442ee8c43087e134a207c26905b225a432a8c8b00be4f9419ed3f7191109a616c82690e8d0b6613486530c36185c64882d9192e16dc0fb82b50eae17f42b58569067a177460a843b1895100e6dc856a872715641ce859c85b30b643298657165a195464d85530c9a26044be86510956293c2ce839f073630542dd807325ea4aac88483b71dfd0b6632986551936154c9a942698ca609a464886530bde195464d8603193e0e4c97a92ab00b607ac2a9864d1302195c596897d0c36194430b82d9094e30542dd82b50eae19fc1db905920aa100c01881fd157e176c2e7823d1709100e0a1938f285244540bf43b7859e085c875907908050b6632982d90b76129c60a42d98ca6195464d8c9f07264bd4955805b0aa619344c08657165a25f43288e2f05b2085c2cc83b708074e3c1a543b78c8e0ac416d8529170a09440bc8397a0be412c1808fee85b3194c4c086551936195c596897d0ca2392c82c905505b10e4e3298c970bae186c2db81f726350cf61b0849f18d90b663298657165a1944168c49105d109a630082688587043485a42c1868e4a72149c6151b2509a632a8c8b0caa195c59587c3064a25bc4b98447285d0956016840281fb03f47b08f4f04aa3d72002c06d0009098e22b8653063a0d64687425d8a02044c7278474813f178404f850304c5096e12f81550569095e2f58340846b483c97a41a18a0213f463a419da5c64b6c63a415b8c8a18dc172413382920474744410184d20b0418a831913d903f607e904704b6403a07ec25d04ae4012000c5ff1cd604040718000800b075c1a54003895a0bea000cf35000215f409940018bfe39ac000806d0679000600585ff1cd600040018d071a0a08ac1188f231e423ca494b911d03ae0b6420782cf000a0d2c796841f1e5e03f43fd4139a1fa086a099c5ff1cd608ac1188f231a5a3c8207ec14f1015032e0af8147090e124c168400580e204e2000c02d076e) (ReplayFast.packedGroup 6 0x473c1e786130b320fe41ff81891eaa089c73c46d7a39e0f3c1fc83ff1ea109c622e82230d521a7435781751c0e248c41b87e902ca059c57d83a1239e10941a6806f27d209c4136885f255905d6111845d0d5e20dc3f48afb0742473c34e8007058e10941a6806f02d619c49f486a90d461ab408e80031bfe1b5c4918e2b079e09c413692ad02ea217e0bb803107f20172370c3ed18f90f3e30985990f2e0f3a36bc2fb0bae12a436b8b5f16ee07dc1b086e08daf48c490f8751237e20d491a878f062606f44f5465b9c56315c8b68c388a37088c3578837058e1cca1f7c8b721de04d21a8cb9721de2e52163c45d0d5e1aa435185310eb63cf44d683a108521fa471a8afb08760d42111c6af0d46088c29889bb1e79088e0038693058e088c1f7831106261b5c089916d0a2e12c4254878e87df0eb400382c70552088c19486af13460fbc74e87e1095212ac0b582f5023a20d44ca8fa50ed204ac0c4922b1ec643bc28d83ff162d0fbe1118007058e0fbc923865b163a162c0dd8c75106312c451d43ef84461a4c1f7878f0962044c0e1916d19690fbe1118007058e1abc0e183ee8a371b043bd87690e02434c92090cb04420cca1f7c2a90d26132442f83ef0a26065c41b816b117a1da436d90d30e0220c415b88292322052c20d851a90bf044c0dd916d13c612c4598465b8386088a2c5c65b06321abc41386790a26202441b86c10b15088e00382c70d261174357822310be474c5794223844628b457f86630d464d12516c007058e28fc52a84a917d64db45164a558d5e28fc41b816b000e088c163832913461e3c18c865b0e1a1b6c41886bf0bde0474178899514663ea251fc0070446047416383290d5e268c29182f10f1e0c644ca8fa51467044c5034a3186520bd45098beb26da2652517cbe30bae2fa24f5d12117ad088e00382c7055212c44f58beb15fe04d49b68a2d0a26088a516c007026a2bfc15486af106e05ac88392f693d7001c16386af08ba217c4cbd24915e5217e32b86791b8e202440388b70d82423418c870d132e1c1a163c6af13461a4c1638b5115b22d1432d811310be12c48b68b4e90bf0a9c4f693ef169e12a40de8b48858f1a4c163869310be12c4200811322da270e0e18b8c91872dec9248ba090bf06ec3fac1c313ed0b1e19484a909560bd41638adf15d6163c8b642c7823a0a9c2c78f771f4a0b1c18a8dcb1741163e089810d13e510060e18b7287df0ab43fa8d7e868f044c5bb4223a5a21c1a080c45d18b214c43ad89c31359001e251834707ae1abc250845d0d521a8c08080070a6242644d687e906a22bea003c10104463ce434e86a90d5e0d1c1ec858f08ba4fa400382d9134600c482a80e90e66041a003c40104461abc2508101094a0fbc22e85970e2a001c42f420d8b360ba2003ce0f021215f426489a30912083441b889b0246069c17181610b32230c35d872b08360a54003485f868e04041118f390d5e0f5c22e93e913462bec29992ad10be0ffc13b485f865647f417144018202088c79c869d0d521abc1a384a107b20f5c2c7867108ba4fa44d18dff113214cc82a80a525164ab44564223894a0bea106c20d0bae288c53389fd14d216d48be420d94be298448d89f883c319ec87785b51861040617986a313d60ca41f784a10d5e04040f081618292268c0b08e0f132907861e885d703c22cf4086820c82030d1c1f784a5020108366e58dc715d107869b68cc282031abc35189eb145a0ca4080820d0e2a40442508e0f1dea1a741119029043e08640f081e30f05083622e820d0802217a516c45d28320eec10684a50fd203cc744840510bd27ae2989099137719a41e385ff834e17fa4cacfa502963f2a42fc32902023e940c48f628b1f19c422e82af21fa268c17443478942128c1d6845d0d5e265424f84a5068e0c7408491e70f1e43bc40490f3243e2d0c245c1c316d10d1e1f786af091612941d684a31346265423f8347070a013c17d8e89145e28dc51a897d13e1122e22e85970dfe488c18e43ef894a0eb41f783790d5e128c250899506e21174354869d134611fc2c785330916217c324872d2602353242fc51306f20dfc2a9911910be28cc51b8a35146217c4123485f85f63a222c7c6af134612847f186af106e227c4d183ef06f20dc41bf84a108ba1aa434e86ad10be127432481030b1d217e357889f093e0fbc23f89a309420de41bf84a3075a19c417a92d5017a01e47448a05038628b21f7c6af0942128c22e831d094a268c1f7450d85f622621f7c45d0d521a74356835706d209b41f186370aa60bec70788991eae21321d6c45d0d5e1ab41f2850d075a4f7425283ef063a0da44d18597239e4c0442f43ef8a1a0eb41f2847f06fe1ab49ee86af094612844ca86a90d3a268c1f782fb1375271647b8a5517ad26ee338845d27d23ce49da90550aa622621f7c32905ea446474481011f4a06244b68f62875b14342ec83ad096212a408e923107de26ec3ac921f13fa06ec5a649bb8bb21a4c35a84750f5b31cc0de8a4087df1abc354869d0d461ab41ac83ef0f5a0d5a1d6c50d0bb20eb44dd89c50d26474a4e1ce3507410eb64e183e508ba1abc86483ad0dfd270e28685d91376270c1dc89c5a5564af45bb8c7f03d60aa42d89164938714341dc92bd03d6250a4e0cd6b057126ee28685d907ca)) (q (ReplayFast.packedGroup 6 0x27fc2528b788263284c2528760814313f45c640338d5e1fa46ff826308ba127416381e10fd2098c396818f034e117424e806f0d5e0e841a691cf27d219143939055014a00cc3548dff13160f94163857d057a1a8c356825307f202842f7859f0c260b3c13684c902c208c40988fcf1f963cec212841b052a1aec04280cf135223f2118c70f0e2e1bf42f9887f1eca1cac7b1416182921f5c3c781610d76226a050c0a500660f9428d82530462131c0a480a102ce0594167805d04da1af2050c2bd05c616647e98f690262033c40080a08463029428d845d094a0b649458e0f05f609dc306901b1e0208c4836420d8d521a74106426388ba1abc1d087e9093a098c8e744259fa23f1c2b18fcc84c711743f4849d07661abc3f48dff058e11749e3842502ee0e8424e834d00de05ac28d800727d21ab42ca8263235e134c27e933c89a72e1c5e982711951098e16393c712fa28bc1318b8f17b62ccc45e90d72111098e9b486af1bee43bc32988091b961b0408484d30b6a28fca278263171528fe138858b8b162bda517cbd9171a05d4516c1bb137731d44dac4a514ad25f616384fd103213b48df922b0a2e37dc33d8d0326a1145e4be8aeb0a2e20d24bec97d0e1a22f45f5492389fa37da2cac9af0aa64aa477e8368884b117435783a10fd21274212806f27d21aa434e872d076616522ffc4fd18ed16566ff859507bf1a8c35683de858f1abc35185311e7a19a4163451b8d5e1a8c331851b0a623cf4163c3c7058e17fa421cbb506ba2e9a36bc1f71781146e00384a3096212a49e3851b02ea1b5c0868a070dff070c51d46d7855242d401184fd0cb706ec51d451b8a3627cc0dd8b448a37513c245c58f1d010f3e0118313289d0eb68468d16867312c49a242e78c8a226213ac72d21a205e2111c2a903ee252a0bac50102263552011c50124a5001e01184ad04ea008c0ba85230a26088c1638671000e0eb422e86af27d20b9c95483cf095e479c62e8679101243cc19c8b431cb228121e7c69d0d5a37f46b18e4d05620daa173c275004605d42898223058e001c1d68693095e196c2eb82e68673122c4db84ca85cf0b9c62f8bb9136e3182122c5bf048909d621d802283c31ccc36b410198de175c63940238202008c0ba8523000e078425891af0bae320c6178b9d04bb0d8412e41e18d5e07840ba85330a5e148c11182c7000e131c421843f0f7d0786080802302ea1abc299852f0a46088c16383ad08ba4fa4354869d23ce078449188430d5e4fa495680c901ba22b4102800900360ce437f41e190864ab428d41018202001c0ba85230a26088c1638693079d040601186af134605d4299852f0a26088c1638671000e0eb422e93e90d521a8c356810104ea19140f08827048e0c3c2f782ed00da0f7e956861283c30f7c2eb81e105522e7a080c6730f4e0b9c4db81010bae3182173c98f0bae2db213ac175091214cc29782230ce2117435793e90b4601b457a402382ea1224291851304460b1c33880070d26117434e827505ce008c1e78d630aa60b3c2d143cf879e217c12391d3135b2f0c2f88bc490bf49245e443cf879e070c9248c76879f209c123831303863ec2011c6ad0d3a1aa435783ad000e088c163817500460f3c291851308ba4fa48cf87270aa6217c4d3921f026a044c90949a7971a25f60e18b4e90bf1d44846885f03862f945f3927317d5217e6568cb124e632d21e7c52323ce1e9c4be885e8047088c22e86af0d5200bc011802d0036155437f93a7079e24c24bec5230a2625f42a98c5d0cf2201c84690b10386314a4bec45d26f22e6437f42e782ea1abc4d1853304460b1c338845d0d521a743568f3905ce191439682af056235341e78efd07c1217e9248b648997492462043cf8c8a1ab41b442e79ac6226213ac6af08ba1ab413a802d0aaa0f6426586fe84eb001c258811d02ea148c42186af134614cc2978223058e11749f486a90d3a1a8c35682e720aa4ed44628d630aae041c27183cf04ea09b42b8840d0a371a8c35693ac879f1ab41ab93db255a101445642e78d5e05d422e801703fe1bfc980837d20b905d6111867108ba1abc9f4869d0d5a20dc1d087e915f601bc1a6817505ce12b41e78dfe85cf05d428d82e704451e9e9248bb285cf117435783a1106e1fa457d834d00de4fa434e86ad05ce0f3e6b1886503fe4152173c45d0d5e0e8441b87e915f610941a686710d5a0e6470389b505f64f5a0bac51b08ba1abc1d08223106e1fa457d834d00de4fa40ba80e905c60064173839b04350b9e0ba82230ce21a8c22e86af106e1fa41d08afb0a360bfc17382a502d60b1c00391cf087a0f3c2eb87a7234e07860f0880921e607dc15a47a78bae28bc5f3897d16990f3e4c783cf145e269c9678be0879f46b49468271a1d217320bac51b08ba1abc1d08223106e1fa457d834d00de05ac163867127d2473c0ba84b1095e381c13886d7054a41540528983079e09dc2eb81eb056a1b6440981e119862e748738be6879f088c22e86af106e1fa457d83a1239e01bc1a693e90ce2146c0ba8e070dae415405282a502ca059c25584af09620b1c003898f079e0d6402e81eb056a1b64409885f038628bc3d38be090bf329c8458c168daf1aa434e859b05d90f3e111845d0d5e20dc3f4817504e205940b38e0715f60e8435186ad0dae) (q (ReplayFast.packedGroup 6 0x19c41e385130b7619ec6c988090d821d9418584dd0b8631ca2b1c711106a1da4360922b0ef619ec291c22f0665146649a8c028833070c200826d021200fc00386a300be044c08689e31476291c50e885d0ce205c41388a59281a294c32a85af21f220243608835061e0f1c3e8848d2266146420c8a508a331abc22a831d0d520dfc9e29055236a041c4624401807e100425285190a3704344fb451983860bd228bc10d13dd100608982f5007e1002136c11304da0bd401f810d0fea09b417a803f094a1002270c55121290bd6089810d168a12944f6426d822600fc003851728921a2432b86af0d46208433c88090eca0bd443d826d177a05c426f85c1178909b63578657007e145c3518007055a1154252826d27de284217ac44b04da2f1425288f717ad09b608494490ce60af43448657104219e440487650d820ab42708181061e0c64a24830b0b860bd41368bbd0cd20f1c28984dc85eb0c7425282f50f1e19a41e387d1058244cc7f645178622138684488090d82060497b44d392da22b2237c46f06d1122e322913688ef16dc2dd8ba888df23140ff8356884b05c4997921e882b216456c43df8ce60bca01fc4ab007d0d363b08bcf026a06e218dc11316f10b1e0898ade84ef044c0dc426d97a22f2445b81b884c743240ec420d821a044c51c41e1882a1b720c5c10d146500fe0c5803f0952127c00381bb03c208c4089858f04e205c451c41e183c2290c48d89f283c314048b68a4d13fe1f2c15481710f4a46fc9dd418b807e127c25384a9000e1a8c0c58501022645b40f086690a4e0f1c18781bb149a27fc3e581710e5d07860dd8a6a8317062c18787c3037629120c5c1bb1472290c4f98a45143205c429388350ed2434c915818b243d06e672787ca831743e470e86e2807f127c2548007007e127c351818b24922ef45038bc9168a04343348527078e0aa40b8921f061e4b020d9c51311cd062e24f84a90d462f3c5e3823117d62d3c3e586690a4e0f1c0b887a5061e3bea01fc2530d0600fc5e78bc704622d3c4818a1309e605c422692fd12b21e943d781b303721ec48df86c70db2137c26d883511f6229c209831b07d63a4a01fc6b30d06194c0c58a091082281c4f684f302e21134089846f12b21e943d7908d0f6246fc36386d909be136c270883511f6229c28c831b07d600fc0678096831704340f08dc70d2600ce8b68b44800f001c28d80330316083424f82c703c3098c0f08501140e2d145e3810d1235078634184ed21a637dc0f04263979209b450a850108ed08362558032831700cc255849f1d3a05ac163818b041a06ec09582710b1d08360c5803309560b1c003849f1d3a05ac0dd91010a02291413889f28317146c3578033093e12ac2538e9d0fd2148c163800708ba09b40c5867115f637fc17d820c84630434857420d823a1fa4106872d0176069c17185991f5201fc74490ae8317047419482f526da3e9485787e9132900ce0198277000e146c118892304c500ce13b80070a3600cc338823104c619440c5858b1691062e9b487c103160b0e0dd84a513ed062e243818b243e1d440c28f1884ef001c28d80330ce208c4131866d0ca20b1c13b8b8f195e4da424384a1183e16bc0c5907084ef00cc33882c7000e146c118826303862d4458084fd0d12340a131c2c72572098c5ec81bb1369098e34181c3169e13f415490b5021a4a8a118c0330ce219b4328851b000e098c16382310d060b1c35784fd103246fc13b86f10a2620dc0b5938d0a2d09de341938d26d9098e01986710a36001c163866d04621a0c9b482630f022dca131c0330ce24da428d8007058e19b411886830f0200cc338851b000e0b1c336823118ea31c43778b1c846308c45c78c7726d21a243c0423184da08c434488c2846313f49c640338a360b1c003803304c609b41638277171e08c463b427791861a24464924e84c700cc1638276806700cc28d8263069a4a9c1a686af0a36001c4d3845d078a144c18984a5058613f494d42c38d061bc430d81c30586295a1a6c6af08ba0d341e241e183c22d3a1a6c0070a36144c34181a1134e0d3418986f10c32070c8e88c74869b1a0c0d084ed21a60782131c2630ca6001c3418dee852b041c3d942638d5e117401983c50a26017c299852f27d20d34123413186262d5425289ee8067001c22e86af27d205ac01985130a5e14cc66b8179003e04c41318683052a15cc41590cd069b17bc1ef42958ca60b1c35784fd0a02140c14a8b49177e0aa425293ef14150a56329845d052a513c5b484a1063a437c5ac835909a616d46878b8a852b42c43b385cc84c70b1c13184fd0a0209dc63b42638262146c163800704c6230c25284771401098e09882c704c61e3c252885e84c70b1c003826304ef12943c742638d120aa43c092468263146c16392b90066335c28987e902d6146c00382c70d46098c25289a704ee28c45ec84fd055204c213bc3130d0620d43b486db21a615dc0c5921e84c71a0c0d0857309da206441590d3237e269c0f0831321ca4eea0f0c135243d00ce0b5851b058e001c35182630066128425781e1034209b434181310552122c5bc426d9742321c118c68902e9078601984af094205ac16380070f1e37dca2782710045063ea27850305b2058627e8b6882631a0c40c91bf216a1e0408681310b9a) (ReplayFast.packedGroup 6 0x7060e08c570bc22b320e0c5df0bba2ac2088cad3159a176c65d409583ee42942d68ccc8083144c84f403f8b5a15aa003c03f0066001c020809502222e3487a8a2d191e05c4351846702264fcc1ad875116621ec48df867105850106020811183860252020c007007e1a8c08884a3250a0254129804119162df463293f30ea21d740558b270c1606ec523404189460a343518171008231c40e0810d1476182c58e88bd0ed2090638080aa83831a8c1ad8b1d036b182c32d404182e2113408993f3036a1d443ac87b1237e1a0435a881b09b6173447d847308260f9c020887f0a3e1ef437d4095806600fc00386af0d5a51240e08b4917962f640b884a3177e12b49f98113089a1d443ac87b10d021ad440d88fb08e60f0404a8359081a210a0e0c1c1000e00cc1208bce83830bd401981c1254a2f1a17ac1c1094609de0de83208383001c01984670d4609dc0e081490c160d345a741c185ea1ebc36c8113243e070217ac1130f9509de13b82f5082a35ac3e5430b86221ee4055410582fa44cc8988105005a031c1cc849c84e306a48994111807e00cc003811121ea19b435186ad04e22d3c5e78bd90d120aa40b8830b026a2f1c2268317060e0c3c1e592ef0f6a1ae486987a9114e11cc0f588650aea15945f043cb8a264d641e38bea862f1da43d487ca861700cc0888271169e001c5e78171007e2f6487a86ad062e2fac1858b4f0d1221e42ba88190d72110c4ba85c917cd0c5e019811104e22d3c0038bcf02e20aa4344803f21ea1ab41858819237e37a4183430b97ce175c2ec8be11776154c9ef4271822200cc138803f138509c618b8271007e00cc00381110386323c252830a86b736c487088bc862f09c401f8033000e044487a866d13861a8c90f87510f6246fc16181710386323a161c8350b9a070c1878cb5191e4b7c97c4271807e00cc0888113021a070c4dd411184e2044401f82c3062e044c08684a3064312c45034317862e128c0dc8bbe862f12c40dc81bd0946281a161c11104e200fc16181c309620c2e90f81710ea246fc2e6878f03765032161c03f0226043425181c3106109c601f827103860a36258826c84e32d2425881c0822300fc00381111796090625881bd141104460dd803f000e12c4085c1c3148d00ce0888033021616ec6e942398cae41c20d9c669068a14e41cc41118222070c0d94111807e001ca2481b30066042c3518111094206f42528a02822345b490f8751237e1ec41548689216a2ef411c81710ce2044211cd21f0eb21ad415487cb20de2bca0d9c0330552042c01f800704a608e40d99449174e2f2c47684a102e22efc226824115ee487c3a887590f6246fc34086b51036136c183818d08e6104c0d18317019e1ff2120c03f006623cc02f810b08322f5432a82a90b6241c20d9c0330552042c00381b302e209a46e541b38366042c019921f0ea246fc15488bd047200fc02f8007181625a41348b2720e210642d88c8a8367042c019921f0ea246fc1548307061e173441287590d021ec411c8689007e1a8c27b90b5031a025413884a104820fac40d84dd036631da138cc1f0cd20f1c28984dd0b86306a120c10b0066487c3a891bf05520c1c18785cd0f6200fc00386a30942090461b84cb089a19a497c42418d5e1ab41b985ca847300cc154810b007e001c351823917a6305c64484f702e2487c3a887b1237e0c1c45e85cd061e2cbc6548671078e144c26d844d094231ba11cc10b007e09043498239174e12848b68bbe847309042ee869300660aa4085803f000e094c90f87570ea21d6436c914f237e1a04409920704e2322c0b885b703760c1c0c681f706620d6c11c4271821600cc90f8751237e09042eb803f000e09c40b88c8c84e30aa42e68307061e113c659424180660aa4344810b007e001c85a9285094213dc6054033848200fc01982c3169109b60dd89f6848300fc0858033000e512c8b68b728067070c1208007007e512c08580328483070c25281c1837a27b20dbc71b16c5042e1368109000e1abc34e82710b2a042c22a831d094a12849e2837f038223640db810d13b507060868846836f115482a8d811ac623142459133018e06a41cc936a822320d4185830f0d76194426e410b84e2044c5e2840104e200fc003944902262efc5de811102160fbc0e084510c3209b457986710d46094c40f81710216044446f88e305521a2441a830b061e0a34120865109ae137439c87730d724274122882f219a06dc19041c188a218640b888df11c60aa45e283cb103e20d4185824109ae06dc0e0886687df09c4089826d15e619c42008007177a05c401f8bbf0b2a512415486890d461acc3e4880907de15043b4876d0db61ae42bb84df178a239447085c10e0a4fdc2f946bb8b862f122a0c171106a0c3c328854087df19cc1f746b38d821d9441a84db061e19462898515078e2f222f9c6551785165608982710b2a129494a82710d5e04242528455063a0d6401f80072892128432885b524fa17ca328c10d140517ce0868a108b2b09c42c5cbc127ca175c5e245638caa16c433a4271821a044c13884a1007e12bc37f44198d521a7435692a91bfa154c9bd4271838610642528401007e001c138811302e23192138c1130802001c01f8419094a4a14a1b8563061e09c4154868904da1a8c6328b1d18ee)))) (q (q (ReplayFast.packedGroup 6 0x14742fe81f70ad1112e5aa813d0bba12a45ac874b10150fbe4048307a1e62162120cb61018b49245aa406f89fe0d8c03786170c32376c062409d83ee1534153925d228d010600180410bca02745aa891718024fd460182a903ee16b44a58c04813b09041f7809d0d9a0c1c5d381bd0c16280a183c6cd038606ec3058a1c813b01042f2824107de4a14225809d060e0c5e5d281c318150c1e226846b17522eac57781130552153432e8171062e0c1c9848e2688d705c423588bd0ed211e6869885888d7070c583444b800622c45ad93f516ba07dc2d691c716bd027600193f5013a113a1f7c43d00810f7e8528db90ff10d46279844d021e270493d424184822d545d18bfd02e20d421d8d2071c3a300a1a8cbfd09ee301c600813d180a175c93a848b25e6300a120c241133e0d449248c1286a313cc1a685d706050d3609e81748687177c2eb8aa08607474c6174241a4922d82020c04117de2d4c5f68bf317ee175c279813d09da434c85240418606197c325868b06862ff46008c050082112c1208c030c023874a0a844e84832e8c1e485dd09ea1b34120860b14320d3429381c717fd09065aa8ba3027a2c1412084ec808301041e484f5069b11ac925434380060c0c27f834306c60d341d8891918220d4460793f5089e179c1878a9b07be11b43138d3087bf1eac2fe81f90fe10d461d88c1106c613fc2d6927c869b2d5c1a88b5e8687303422683431c3a144c84f8c228687303422684ff1842308c2a883430082492a1a1c3c90bb204f4719430386062fb45f7844d17e62d4c09e83431c3a144c5fb85d711a10d0e5fc84f317e62fd42d4865517ee175c1a14303827a0c0c6068bfd18264d042ee84ff09da48ac3d486b686070f7c27a83030bba0d346028917180e0f242a785d1047a2a641f785e70a3111ae2f791c0869b177409e834c82bb0f240ae43ef827a496a181c4f507be04f46008c25089a308c2ec83c90f2a427c2898e1d184219542a8830322850f7e5ad8b5716aa0ec61b185dd24e10d461e484f506c6113491987ab0f4a19fc3d8934d262613621a6c44d06c613fc6a54343827a19da11cd07520e613547fa413d8d0a2eb409e81c3183504f6254868504723014089813c865b301c9a18c248473129424f823885c707e450f42398d0a2eb451181c7183506960e18a1c827b1a44342868f220230ba094c52519cd047e1b18ba2817319a441b81a51bfd029e10b934a80db0cdc1b2406b821241c2034c6150c3e02e202fc5e507d500862ec8d78803f141c5a3401389460bea001c00303760082001c013003e000c424401f895e004c00f82ef233e017c05381f7123a07cc43b85eb03d60084036806b00d225ec81388650c8a18dc49082ed0b62195495f405f8026007c177919f014e017c4908563101243cc90888ae80bf029c3378e4d123a249c2db944d238d007e053805f003e12c449540c3854e08e2037c5dd11b9017e00984c505e5007e1ef80138026007c02f813d109d017e25780c2803f030c00f84af08ce38a200fc06f0186004c25784a710da24e402f40138292007c009813d023e04a209ec4a10187030c084806f233e007c00982e3122604f408f42e3814e127c2528e64827b45b427c84ab00bd030e035806902d23a24424406fa10e12b40618439065a008421c806f00da029c448892f062a1b441a882ff0cc2414c490402185c623e409e801300424354102413d827a01b4034886285c715f41a1867326ca04f4171806f00da0d32171c06b027a01b41d8830f05c6222c6c88342876317bc09e806f00da01ac1d8888b05c618e41f7846b0d862bea235c3430e1224321f7c57d26c60d0a1d8c343027a01b46c8435180da01aca104343920a1b4409e88ef05fd04f609e88d886370c6c65c85b918550c6e2d985ad18490ae6322863b0c82191c71c85a28497476c15b86210c4e45520d8c62d212903ee32780fb08f2247a0c7c55703ae0f82024c32500910576705811199324d32025c0e10222012c03d411182ba038403d801700320e7c2c98599095611242f281110e86136c309869f056605b2088c39f02ce038425584490bca122470e84a5090a01ec00a8e37096205242c9859909960ec41a1806901920c6c26d861307de1a7c140816d04960a9416d81b102d6044415c818e863700642cc83ef12aa0a8a15cc1f70b6e40620c7c18f156e2b0427c91d2831f266c2ed899b278e0ae40c78573101208f41a8418f89fa063c11e8ca485730ae427e943d18de135c2358f8c857315cc43c880906a1044608881a1057232ec56693cb17290ae69e381a1103215dc8df86d909be07e418d82b902261fea26fc78115750c6e0fc942506360ae226ec1891ecd136e701929e87df1ab400383ee87630ec41a287cd09ba0ec402784cb068a129426d44dd87624fb226dc387070617a443244d78b0a044c4e044cb809a0efc8ce448b9042206430c87b109b6070c134446fa61a3ffa180c301169d118e232846300610a56321829488a33d9c0c48faa88873c3c0ec83408833014c102440d82ca22820a6c14d1de9100628081131d650fbe3519224807f15340fb803e87d7193c3d043e7a112423c8c843cb8d062e421adcac90afe2f6a1a6d06d1c7a40ca190c5012431051e0d5814685eb022414191a4858717ac23792a906d50a3631d86450b3d) (ReplayFast.packedGroup 6 0x10d41718217052a012c1cd801d05b6499c22785ef0a26091c3c7401d8096085c3378673001611140648145035e0072171c2170cde012c339839b064612349a742df8d5a4ef210bc04b086a012c1cd866f05c6085c32382df0939085e171821700960a541c78251073638741ad4393800e09fa1adc5ef0ce60bec005843b088a0efc304860d019205149b589b908ba0c3c98a835b000e01721add26d278e19cc17d8aaf1042186c1ad83931d12071c0848bc917a206e45a84393948a29845348a4f13ae0fd451b438f871e012a171c04b07360c8c171438f8736002c1c7864326d60b9622280c885c719cc17d866f00160b9417484450f890a56253804a80bb09e420c827c8097012c252804b093e0172025c67300960a342dd82e2809711dc0258513136e0a52199c4210a790a5633985b7131d04de32184950b39017623b85b70b76112c60b404b9c3a0a3434186b7009601742f782a5026d0a362dd85bc826f11dc32990ef262a202418983ed21e60ad409b87530b6e2e1a09bc561026d017602585ef1c3a1adc339805d0b322c6422e828d21de201c8468809258a4a142b991d311b604042eb908118cd0a36348865b0b7630546188c270bae252209bc5bb16b5017602585ef1c3a1adc337867323e20bb418793150de1012e70e86b70cde19cc1c984c7027e01742c9859d090a0e7c0258137051a166c15282cf0de243bc40490f3233605a2146d29f02cf440c078413780161a9434f8613026e4a8202ece1d0de21adc70e8673098e04fc3379353051a0bb4377816508ee002c87788130dbe43c402e87330529017600b86ef0d6e387433984c7027e19bc2d0828d05da059423b830f02ce12141c986bb0d461bec05d80dd087e44141c0805d03d6194c8dc833304523cfa37dc5a10d761ddc2f286fb00a620ca37dd17500b620ca378d2490cb51ade21e84ab0d6d164e321859309391bbe33785a1051a0b4235bc5b70b76287c5f986b718011af60a181188d771aac35086128d6f13fc93543ed87da16d45aa44978c86125c9e846a38e660f12348cca90b6a307a32dcc090b6a31f22e8c1af0191109627b84248a8348446699238890f085c9e843338efa0cca20dc1c317510c66341868519790c5e2818b02860b117c2a042cb8a02140c5f642ad83d6438a13dc75d25c909660b58baf06a605ac5d78b0f037628945b082ad096e309409e8c070ba21e02122c50109fa2ffa0dfc92903021f2a0b5c041036e05ac0df8245093e43bc35b8809100e1b0418c92f702e20c5a122c04117620b2c25b86a2837f2bbc0dd81c313ba12dc583416b808206dc348865702d619e440488070d821d7412c814908364c5435b82ad0e1a0c146af82cd059206640e8828b037e196c32b8679101204f4011848724fe0914916827a8d6f2d040e18b5888372ec4165c1c3183d0966263816b8d220104255816a837f43bc40986df104e4c5420d8809027a30045d49043066616fc12c81bf115105ae32b81b70d4643bc41393151012201c409841b0d821d7436f86b7055a1c3418282cb0592021c076828b02d648e40dd847082d705ac0b88e9d17491ade5a081bb13dd1ace5d481bb143d1a8e5d881bb144d1a460208b1116122b6c5778b050ca6140424381c30bba2c1c21e8b028cb70ab48448cd107ce23ac404881308361b0436f8305277648e4141865a86330c6484691bf0e0e144c97b816b12c9196e06b87308b9f044c83841b7836e2bbc0db85cf168106de0db83110e362c42020c04109460b8a328c2a70e250b8e1718baf0082127c1a9463989fa19da2bac5e512690b8e17184a500810b8e2ba86cd00821a2c50f89ef05c6272c2f393e50bba285c00383ea85c7287c2ef82e32422482c3a88a21237e113c187878b047a288a30cc5b1184118160dd8bae8aeb15d42f9c1bb037a2e9a2e8c5d7185d172e11e93208b8713f458345c189fa2d622cac50309fa2fc2245c531091515ee0d5849c8aeb127c020403f9b7200fa07dcc0b286e1f2a001c00301f5118e0018462852b000c14a446f800611ba2b5c003123d15a6001857a8587000c161456380061ca21dbc003076d1506001933a8697000c1a540e9800603a229cc00326fd14d600188c48a3f000c3df451980064fda27cc003280d13ce001860489bf000c9d344db80064ed226cc00320a9116e00189ae8867000c4d9436b80060daa200c00325590f0e001879e8193000c0644363800610ca018c00300610d56001845a86a7070c60e42758bde0c3c1e942418bce24d2037c5df00dd051e1b18a1680df07e42004041808201bc32f85350c961b3434582410a121174298875b203a387413a82fd06aa473c1ee8353093a00b425882dd028d0906120804084eb069c0bc846504e90ec6292919926ae0f0a037c04100de1424120c53109b101be120804100de30045f685dd180e2e8c2818d3f10120ec40e18bfe876314941d8406f8082140426d899f0a62387403744d5a39e0bf2037c13d09aa13b4915806f065a30bc18d927c80df481c5fa8c190b6e01ba26dc0410a4a141426cce1d091513562ee85d717ed122e334899c88d71f7c1e1444b838e287a120c00304822d6c458844b16a617949fa8b5d0b5a000c5ad8241116201042258b530bca4fd45ae854d0d1614249918b5509522d6427c846b0bbe001c53c446b827a)) (q (ReplayFast.packedGroup 6 0x5ac339800505e616ec0db83291c42059c2a98fad2552002c2f593dd0062409c0f5835506d2193c3368783000603fc2528fcb09ae124c0a685ef1406438c513441b827a2c34581938515b505ae2dd80050ce605aa1fbc5bb02ce106c46392f503d64aac1ac83f7093e18a42ca856a87ef001409e8a7107ee2c0a314c629152e176455046298bb617845fb456b827a2e4220dc5bb0836059c2db84b70d65106e2dd85b70836305a1f5c5ed07d5148e6ac92e489af19b471c93528887140c27b8b128777115428383a10776012c299872c858f13dc622428d8a0247420b3c28d0016146497a81eb02ce001416390ef0b762024879852286071d443ae90ca82cf0014146816725ea07ac95583590016146422180050b760914181939888874aa497a92ab00b610f410c84d68607194c87784431012189c8d942c7a3862c920b3c00b051a146497a81672556016c2a980050402075c9a985ef0b762e8c60483e71609059e1468005001614642dd81b70ce60c3419493c725ea07ac95583590aa6193488682f302ce388420782450606470c1634523a4822c1226bc97307050b1e26b85db058d135e26b8a6c858f0b1c26bc2a909ad0b1e1638b8088ef1a4413c428d851a01042da800500161b3449a8601268e17542f2875b24da324c6818b1f166a2c543148b28851b0a342db847721de202440990f30dbe15ac18a8523248115ae00285bb161114362d88a0e803b16c41314005803a00140058049042d03462d78e350eb5007632d80050d16007432686730016178c0688455094a4f742b5837f09b2360429a81430a1915ae00e865b01a2129422a80050c9a19cc7c186450a1a050c2b5450d8cd61a2c286456b800a1a2c00e864d01a2115433592bd03ba178c02493dd094a002c2b58031003e014c882867306970bec24740d1800a196c00e92e7069612ac35180d08697196c00286cd0d6e06cc00e85e30ce61bec975834921922c641a592e90c8a1bba1a5c00512de0124366866b0d160074326800b00b608041a58033119a10044c1854320f51bee002800b0de301241db46b7800a196c02486b725ce1bc425580d18ad2034493546f1803a196c2f1800512de3e0c2aa83990aae1914321867316321bbe26386cd043625bc024800b25da1b0c91284010c251ade00583b68d4719342f4817b00660c3232dc00b000a146400e45af8a621fba294d2b120b9134e3418685198105162b8846e800b00142538005093e0512265c5b117e911b661485db153d10fe342857328a2176c55542cba552134c1ab40d1859616bc06842e5852a02020a2c00505ca0514223800b086e0322172c01d000a0b942f1843d086e0d242a28afb073242a452542e58aa619c417285e3001610f4223834902ce03241ce8528848f06bc29e40fb8b6232ba002c0fb0942001421f8673003a03ec21d800b0ac6178c33882fb048e050c16184cb03d611b2265c5e300160d5c9e7836a88db48744a18aa71bee221c36c9376888725c42364005887e007407d85e31bfa4bd4265800b0ac619cc17d80f1000910fe25780fa84c706ec0e18a5282cf178c7c1879907c103ee0b380fb0ad216ec0e2c1bb1f0103ee2528673087e0bec21f816701f6071400e85e30692110c32d855504c51a4690d827c8cb719cc00e85e306923e0c975805b070608041a2803316324574296864992da09f2296c2a1206d110e339801d0bc60d2432683e10c7a19142aa87cd1632144c413830f1f264bb221fc673098e00740b385e3027e10fc29682b107c2110c30dc4cb02d1186626c8d808a5b191429643e38c8a0f8a26dc00b09b5182624993ed06ad15a62d885bb144114b631b824689b700c429a849786de3e0a1f1d31707c103ee07d81670ce600742f1864d0016131c1bc845521be19c482e836900ae0f8c31e853502861432123c8d705d104c600593dd06f2437c1b485570ad103ee252800b003a091c1b7837d09b2059c09f86710bc619340e281310ae2136c21f816521de20249108497031e4e8418793150b764f640e180fb17fd125e26c803108de11847ef8106887f4e7c0c790fa82630074123836f0292178c1f0864302610ede21f84310191091e00e85e306d2155432181490263059c0e286730f9a2c642898827048e0f3c2dd93d923a604c2131c6530ce61f3458c8513104e091c1e792f10b764f644db8b58838b16ec61641678ce6007495592f500b6154c33785e30c9a002c1728167038a131c9ee84550a7241e48898448838b129409f8673003a059c337855305ca4aac97a805b0c9a002c1c1897309960edc131816882cf4aac1bc8167098d00162a9866f0c9a002c6b19379000a125c9a741678016193495592f50aa619bc172805b06de136429683f92212101430481c502ce0932304c5530cde1934005937902da0014725452d827e19bc57083b705d90f1e33583250a5a0f1a2dec5d9079248ea2d0ccc91631165e28286b0803b00742cb84a7071d165e00e8597089716dc22583ed038e16762d88bdc8b2f0074257838e892b140c61c444b8b62296a213c45509390fd64b2842706450fb62d88ca2871f16dc2dd861886b71234176432388ae141c2cb42e58c0648f2171c45d0a664daa16dc0bb017a14f2025c64f0d1a115c324401d803a12840254295849a071210bc43505c9007602584af0096) (q (ReplayFast.packedGroup 6 0x195c0018415036200cc33a8809100e43cc84683ef177a2efc11a90808363129432b80030cce09ec1888657178619d42a881b084f717bc1e9830f04f6195c188427b8cae2f0c33a821304f6201a20ac37b000e010c284820f000602cc32b84a50cea202440390f3211a00cc29186bf1b4210549b7452390b208d2019c03317b508d65e4823513590dee05984ab0ad6000c01186850cae19d433b88090bae43cc1bd4043816612ac02142ab8bce34ea0d8c1b1101d047e1af811e83db12ac05940438cae15a434280b30292000c2b5921d0cee17648448807101e18b440490f30cae4a4c6d881eb00864bd492482a70eba1a144998c3b0a460aac0f6855124ba163419f87788ad7129405945698cae02cc00184a50d0a487427486768a6f17645b5423b83d608ea197c911065d148e1098c3a89d3492494344b390b22a2a1bdc85917810dd6342853686771a148e642cd8f863212008c6570cea20248798db12526010c403875d054e0b343f286850bae153c4118d0f03e2410c4449193055613dc0084311854e173a17cc5d9218902ce05982f913d206ec57e42f9816610fc50880030cae19d4403875d101243cc4fe831102550a7e63c827583ee4902059c00301660a7c33d880921e651444ef827513ca49244f0850f06f24aac96489e7231a0aa44ec429f83760a7c059800314de04340f99140853f06ec0598003132e09d457c85eb0ce60be41bd81bd15ed09d62a785d703ee4a62110c1bd151d04ae32b92410dd6088497240b3853e000c09582750cae19d440490f31b624b0c24f80b2825709d433982f90676195c33a880f0c5a202487992411b6207ac97a849f0dc6154484a83750bde36d43a3812a8677195c33a880921e6178c19d837b800e0dea19dc18b1b6109d6259833b0cae19d440490f3248207ac97a82748677195c33a880921e64b0c19d44b389d212ca13ac6570cea203c31682630aa20dd410990950f1e09d429144b3a5ea19cc17c92a9043a12ca274c1eb2525133e1dc92bc89674af4079886286f7142c1bd84cf0965139e2f382a1130609e2272c40104f10a7e32b80030cea2024879829f09ca38ac6d844e5893e14a2267c0f301e10a7e26780030cae19d440486850bae410c14f44cf8006195c33a880921e61f4c26781f712ad133e6da8a0c899b1a146c944b386f618fc078831d0966383a14fc6850006222432b8675100e1d7440487e50d8243cc3e98e0b12ae491414f433b9b6204344e4429f808e208c2a786850cae0a9c6d881f124de0b3419d80eb09ce139492184e9099a133c9a6881d117a0a3c14f45378bb6511a294d1b120c62f4a1c7c6370b2504de336813686370e3c18d445b892e116a053c55b014d0f6628483d88a1b010461343c78d9e0f1a24bc555092d116622c8978833b06749d144d78da6215a269c6891b2d125627f8944889727142eb91b120c627aa21ac5e706f50fde00d80a500b245d2034c0031b2601a463443f5a0ee41fc1d38f1a82470c8c1ee80c702460fd21f3c36106be28a21bbc4fd18e50b0604090c1058212721bac5f107cd0b1e28182c685ef044c6a1878082ef13dc61a41338a02495a07dc501242900761ba92bc800700742508002803b000c2228003086a0072019c4fd23a62f2200ec0fb0bce000c0058033003a24d4253813307ee112c00582c3041e10ec01683dd02ee1442099c6cd0bce002c20084f30c25007607d800306ee11041fb80050ce60bdc00582c3002e12548b4811d003a04cc3f4843b0152123a00ec01d0a19125695483af843205aa1bbc3f706ed0ae631982b886ef001433982f7023a0ddc1948fa50b6e38aa098c3af093903ee001813101f6001422285e30d9a002c33483ed0546184c3c983b907661d3c232d13b1f050fde257800282ef119429b817705f90fb636687d109e60f4a18bc5010929059e92483168263000c253816707da070c09840fb8006110400184a101f504c62db859c81f7059c001813101f613f421d83f6826300140b38b3b026210ec00143f7956600149c685b109a504c690e8df70b6204c41fb8c5a87db16dc1f644cb8a02140c620446d8a0213f458e441b917649a45ef43d18bb632f21bbc0050b6e0f4218bd331156e176c63c416780060ddc0b3416b8cda37d20b3c00302ce05ac2db850109fa2adc2598ac082d7000c2db831702d50d562818bb6838b13f42808c6e82d7001428084fd02d612cc5974167800607140b383550cae16dc8e98853156e12ec4e941678bb6059c18bc1f32385071618b8355038a2aac2db8acb15225144153875f0ef62024917830f062a113c5674355800a16dc5394317910e1b649618316838b002c2f28935038a208432b8317800a50046a941c58b6e0c620b5c0050b6e2c7a0b3c0050b6e2cd2098c5e10bb22b42001c5bb062e000c1aa816b0262132c0e285d90a06059a0e2c0030b6230a20b3c41b02cd04c62f38131038a15a221fc65710a50d562d885bb00060d545fa8503000a2c2c236841b827a340a1aac005000616ec20d8b0b0cae0d5220dca9f1616493461043f78cf210fc4044355862e0de486f81090a510c5e001924925cd06de280811324c9059e00285b11615000e1fb85bb02ce00140b58553118e409c0f5800323860c5a001c16b001614642dd800507ee05ac2a9902703d6059c463841b07ee) (ReplayFast.packedGroup 6 0x24a2173cf590b0e3dba08bc00707d501a60518069022e2edc8ea80a300d20b9c24f831685cf004408b80a300d2001424f86b71871056e40490f30d8202ca08bc0690146056c0018117093e3134165810d05ce1a142528a5c85cf056c08b849f0146000c0348c4d1b25045e08b815b00d2028c2ec849f23ad056e001806901460c5c0ad84cd1335056e03480a302b5045e08b80a300d20d540018bdf0bb212941738a0c822f028c0348355022d0dc6003830c822f474c5e04069a7ca01a41b885d723b101a624f837100220014034921d022e1a142eb8d92822f492461e4069802200141bf83b10d26132c08b8068876300441b893e5000a175c35b8c3c86ff0dc40088005289a26f4404922121e643142eb8c3d06f7044c15d85651f6d0dc62ee93e485cf0434165414787ce051a16ec11305973e6430a862120e10a4e325846a82830ac40a042578bd60b2a0d5cf9305d9056e274899a82a73b041d39014824b07dc32840fb9262117407d40a3a5ea028a06dc1431131028e06d80a3024a127c00184a50966054c33d83b11011054e33d86b31389036e05184a5093e054c0ad81250022028c24f85d50ce619e495e837f0c9a001c14980db13064b620adcbb5037a28120a9c5d913890496051849f094a1e3c00880a3003a129497485570006193433982570526086c4de88110dda127c338867303560bec092812302b60c3c3848fdb02a627142f8826282a74f641bd810d00e6054a149c0070c7a19c42f1864d06fe036c04881b1094a050c0d542578022000c4de880925d2028c00e849f04ae0b9c16e84a502460a4a173c32f05cd0b761bf89bd101219c429a814308f60b74149c29305ce1a4c1d842e78d061a4216ec6831bfe144c34889b702c10a4e34185030d21095e4de8809251e43149e18a9328a22a220d5c2fb05cd03ee16e849c814703ec00380110ce217ac32680a3035601244b7820f0a2211746a3859709c9028e07d8007279e17ac00881ab00921d1c128895501b6023405141ab81f64f3c149867305f60044003864d12aa023406c80f10356095c35f86e28357086c33882e702b606ac195420d88ea48cc106429381f6001c00885eb279e12ac3758293064a1b34107825112aa144406d808d0eb6028e05184f2852712ac90e80030526000c07d84ab243a0dc49e786d30b791bae003821b25da19142738955101a095a2dec68f243a1adc0e18c7718e230dc63985bd18c91b8e326825700aa11ba369c0070bd6086c008813f0ce2000c4aa86d30c8a0bb4187825124121fca369c0070c9a095c49886bf89ce20321b8c7a70bb21adc5e240fb81f6000c35f40fb8bc61934369800306e201a633d80fb00d11b4e18683d286e31a4c1b846bf8d7e48746c986890d0a0d1c88046bfa43a0dc2034c0691b26044c63443718d6e2a9a149c2930cee1adc9a442e78c8618f417341b186fe0dc40d841238246007a35bc1131ae245ac33a40df81be0a0212ac5eb0501048e12a81228d67514440443b1988e0ec42b941a9835203221e9c6d507a505862818160828319ac0a046a3861e4cca348cd930cf3070c554465b8a12173a311cb6f07922e0a0a0c32502820bb230cca4d079228d22ffc15f0939173e34590dc8b9b2eec5f383c9179d16de0ee87d48a47148c65d459da3ea38622cbc68b03c9164e203827c8b1b140c27b8c488ad707d48e2456981c61122291c5ad197d0cb61ae832c82ef1a243428b9c81f703ec28081771011135628085fe8257140409544b38a0e12842454473888e34520a3ca19028e287a235c45f21710eb61d687a488d3320c64085f1190d105628e8b811a9617f423440db81b609e21aec41506ba31ea214c50109ee31aa1aec35d06c2315a20ac35f06c230fa1e2c48909a909fe1e2827f05f90fbe0de81bb17b10f7652b81c314250f4e3468596876313dc27e8c42870f0694501437b94121454505437784c6283a0a6c14d1f950d0650d8a270a2a2872182d13d060a00c2188c02d070d0c1e959930f0f8d0b362f1855706810a7e1d3903e84ff0fec8ee41118222255a11dd069206a160c83641ed84360ba20d8c5350c3105dea288176825713dc63641298a0613dc5b34117878e19ac2828525025211ac21483dd076200b40bc41158cd64cda059c5cd0302487a008c1ed002102ae1f985a515e2045408b8534802315ac00880ab24922c72055c0110ad6070c4cb40438a020dda008c6570086000c33a88070eba20248798011054e4a4c0f580ab016606c442c92f518fe04ac9ae830f059906c632b80030cea20248798859053d02ce24f80ab8022010c0598657000619d440490f3094a21648914043802202cc92484a5178900ce31184728023195c01980030cea201c84688090d821a140598011094a010c255823b24aa02ac0e18ac9150206c482140ab8cae19d4403875d0cce070c54080ab158508ee32b867510121b0434285db1f4e513c44440438166010c0198657000619d44048307094a001c2f281c30956195c33a88130dbe20243608b7304764a4a13dc091011a09fa11ace371d9906c60d89082802302cc2558003016600cc32b8675101243cc252801110b2000c342888903860402008c011038906c62df9190806702cc0018033094a12ac01186850cae19d440490f30966176c6c94033816612ac1bd80b3094a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c0eb80e50afa0e6c1d782bd0d22039c0478091011a024c0058f671dfe412c83590671fde03349af84110f1a468c85d87371fa20b8482f819b10cd039e32680e50aa6133c0eb83af008a03c49bc836b2555039669684ce81b3044c12540b18272049a04cc00704a9011602283bd257901b6382823f00d901d671e823a80db414c82f4045895e01348f940378b1e0aea00fc42f0d86181a006c037032e007c817800d1f2e03d406c902b008a02c403683a3077e0ecc766902d01a601d437b86a280db00347cb81470162036401b8197003e40bc0068f9701ca40b409686a30132462c0368df881cb02c400f902f006e104c0cb808b092203947e490bb00c6039c1214099816200dc0cb801f205e04b404c86a280db1fdc03640e781a608d2058c0b1001a3e5c06c902b008a007c81780f501ce3f240778ecd092240b46fc815881df039c7e480ef2046068480f828f0e3906860738fc901de408c0068f97031251147a940ef838a0a1c14182892052407c81a80910f25039e06c902b001a3e5c01b8d8f03b23b340778f531c6e00347cb80e7003e40bc20980f507460ed40d0902c83b342ec37c80b101b240ac07a81d881b300347cb896d028d00de01b903101b212240068f97041e37e40c48e371ea5083e818842101b215140e28449001a3e5c202814783123d4a01bc037206104b606780d3046a3d4a01bc489205a007c817800d006e3e5a06cc489205a007c817800d1f2e0e8c01bc48d130e00dc7e4401f81b20ffc00f4037a17a363a00fc12d205600347cb80f5038a00dc1d990ad19921ddc00f92ab0956051c71541d9a4c640ca0d0c7710e2e1e443ce412d825a03620acc29900e903960068f9701ea1244072412d838a50fa06cc0ef1ea501b66c78fc8806f00dc76680ef00d900de06c902d001a3e5c03880370de6456c0c48f5307b625b4271902b1bf20ab201bc0d3001a3e5c01b902d01ea083c03a40d9801a03647cb40ef801a0682072c9911f9103660c08fe0801b003425582de80db03647a9400d801a12bc036811c801b00340369156801b0764815806d01ea131c0b181591d9a3f24069803b04ca01d400686f322e6260409682bd01ca03bc6e780111e1e301c7fe85650519099603684c702c63b340ec8264801b00ec06980f5038a01d437986f522b645cc2bc812d001a0d9c1f28777206e40b4156c6790f39091615383031b610766122806d03b1091607b8fe100da432420282ac80db03d40e2806d08fe09142508777089240dc818889f093637e4252896f0681091603681c5083a1284224406d87ca119c23f902b09363b3412280d3007603d403a86f30dea45cc2bc806d06ca40b40068491025a3f2216fc49f023903d60a480f50fae3b3207ac071112603d47a981830fd23f8207ac07102a23e5c028889301ea052408c42ad83063d4a132d02b048b0eac819420f875240ca0e2c0e11d9a038c4019022834306247cb41338a623872021c29b03e61a4c13288088047083c01181c5243a10ec122846d0b724c7c0214023841e008c00881a080470dcc26a820f08da008c18a82a7061615fc23a944f02660a5c16f85ef055a095a185d21d09de4a143469322826748742f4820f08da1e1418581eb10ca04ca1b9c6e706e6071428c84ef250a487421d848a86e748742f286e7126a04cc3498095289d083e942868d243a13bc1b99323034200141e784750816135410784530389102e942868d243a13bc1b99323034200144de88130dbe0f3c23a944f277e008a1e7d21d250a0f3c0e2868d09de0dcc991944d03410f3e942868d243a1b9c3268043079e04cc9558553092e4aa41be84630a710f3e942868d243a13bc1b993230342083c26a85f1079e19421bbc5e90cca192c3468dfd0aa60dbc98142658dca43cc132437386e6001c23a437384a60c32131c0070bd64aa482e811b0c9a1ac420593cc8493098c1bb411b8c7a17ac813836906e6101434e87070236092413e470787f20a56040829521d603c2382cbe5037629940e184ab195900ce35a8032807b044c5914035806a00f474a45d18842174237fc1831ecd1bf60fb81f315990f461e88ace8df71c8c47d46ef8aee421433b46eda44243cc821837b8a020dea375c5db047a38c490f415585360552130c003217d05560f9826102aa4e4a059c6d90db602ca371c1ff03fa00c20d5c6370c8a06ac9eb46d3910629d235fc5e323c5076e0ed88b28d673c24359823304564092359ceed04523b3a351c067011610448d242638292098c0de8bd48c07016c02a93cc8903180c2d3403f807e42921fec0bb064d0fee1fd83fc80ff179c03f4311802e0c4203fc48101be01fa348c06100ce3be20a9c153202519e681684172061194600287088c3f074414588a88adb17ac9e642738d5e09cc3f1446f89b200c42378fdf0ad9187632686430c7a155406d45bda55200c40ff845a81b719c426c80db006111ae338846a8adb0ac489a431782260c5c86c87ca8ad702ac05144f388ae1a34327928b258d13a61b483e100b611ba1b7c36f06fa1362272d1bf0bde1a8c3c544cd8226320a265c113157512ce0fb91c688eb13f42808ab4882b0d8420a446b85624f9a20ac4150c3a187c6ed856c864b0c941db43eb86c20d7c5d943e7818e181a1d8c64708dd0dfe017911e86ab177c2b5431782e2) (ReplayFast.packedGroup 6 0x9bc39a82f1068a136414a83048673001c35680f70bde045c368922481ef0cf40038339140627bc19e85e704fa045c325807f038628741e98a1b09ee05c48e09367081e03da19ec339139609f419e8a1d022e04f425a806f14310cf629f8386822f2894001884b027a0cf4513868b00821b3428c804d1442287432a92490c7228642ed85d91396045c50b433d9406000c4de815b13dd0ce60268386865f07ac08485a501450c961bc84a11db90b9e27a82e68617156c24343038aa6409a17cc32f004509c62ff84c681f719c407d410584e20412174c0030a450b9e2ec83f085bf12141e242d1822611340b88425129a1b12164c04d04f901ae001806a855b1a849d586ba8533056c5d1420fa4220fa40f5854b041d0a36619924918110a2600289bc84fb2d6c13e8ba9037612c450f427d8a1a309412c800522fa39cc08684a5143d09b62f588cd0a8609f2132d35b1661095601186b7019900862a8802080ff124c03f424b804613b211ec4ad027601d20a0c2c30282085a0c3d22b0cf5016602c92bc816b07e411e921122361d5c05a8187126d090e11e921f0dd613943a840ab8b9637949d8404b892e16f200ec01d009612b4132401d809600742568b8c803b007406688bf000a02ac1218b8708a6092c540880904822e3c34186ec848702ac002801d0046012c45f916f0a320a32055c0051712195433a88090fa60074066804b015607ac121871f03ee2e1a121cb690146090a055c0050cea2024879801d20ca033200ec04b09722e34055801d170e09b4125c00508a62a0445f9207137a2e241208b8e803b012c25c8b8d000a4ff400e8b8903d6386a055c04b0976146a025c04b01562e32025c04b04aa0a245c4824b25e90a265ac85b309620a244fb82550bc6012c5ac80730c12092c763428f80aa2552144c29903d60a3c14442998bc60952147c25516b221942d98b888513012c066811301562e3412a8b5905120a3c25889f70c1201cc74a428f84aa17ac0f98a808513012c08e80ab09622e32055c04b0046474c066404b84aa128c5c6804b03d6028c05589f703762d22025c4a3171a2d642dd804b1712195433a880921e60aec084825509462e345ac85bb00962e2432a867510122e2c86f945116d1012e2518b8d16b216ec33d880921e6128c5c682550aa6083c0f582890cde2d642dd82b5054a012ca2588bf0a32231c146cb8f16d20be45c542898946099212acb8704aa2e345ac85b50cf60a24404426d901207dc88b4255969209541364289970e2d642dc81f70fa6255c5c54255970e09549958b59170e2e2425185ab0a9a03341b0811308050a0e1af85dd0b7207dc2b7827484cb00445c6425580222e342568b590b722b8c98f8b8a8497008c06681eb095a12c45ac89f70926043c8268359255627dc0398b890b6627dc066810f023a3a52121c33d170d08ee87982748173149470e84ab01720f1c6c483630a0a122a05cc5250a0a129c05c423585ce3dc2118ce51074e39220f6c2fb03d9083e57880a2834302cc2bb415188ae0d22026c43d0c9a178c02683d30fc2001c21b8eee829f094423b40f79436288c1e48a16809b12a425580f7087a01340d081bb0b9901362f1843d23c603dc255804d029e127c08e82311d21053e21e84a7095603dc10785e323c608d40a8814f0c0a0ea424f811d1f6a12447bc42358b1a28945338a35149a0eac2ec83f10f361ea42c2849f1485083e9e4804d0bc610f48f180f709563bfc83581a102a20b7c7d541a18c32299a07bc4ab087a028c001820f03fe0bec8fb84dd1f56046407b81a0841f1b54026800302fe083c186838a841f1abc2f1864d0a8d03ce9d483e0809b129c21e85e30c9a03cc02683e1257a18f43228637009e12dc3e7404d894e0134223807a81e7129c23980f3257907862ec84d283b3188c5ce41c58cb23a1a0dac5e109d9068637f8fee833719c49db41998c9a46f20b5c663067105660fb81f3159d051e28086b6825b14cc20041018006343a077c2130019039632185710639033606680e5177e1b440da40cd963a033455a89510046179c0778c6f025a24d463b81f702020f2a096c0ef18de2c7463885ad03ee24f463940ef825a07ac07780e502731b443308338825b033455a85e7163a21949d2821f0e76003207ad1712312439c2a085f10bee064414e861e81df2efc63880e5163a19749d280ef054e49043ab87510c5a1d74164935d061e31dc38c85ef098a2ffc63985b309c103be58e8f57274a0bc400640e783d6470a072c0e516e62efc6398c75000a008c0738c77218a45fc2df80ee81cf03d4639895101ce176461b83252665039e639868518ea001401186770caa31c44a8851901cd03d65df8c730d0a31d400280230bde03bc63b80f50cee19543008c7081eb03bc63b8c7312a217643788c3681df0c4c32840e7a7ca31ba066c0cd177d03960088c74819b31cc0aa8b7280eb0334072800d095a05ac00287050b0601d4022867104563be42b182d0819b033409f80e5008a2134267846b094233fc8a48450819b039403a86710ac60ba203ac0e5001a0af4022808f0122020c046809300163d9c77f904b20d63fbc066828b109a01d43068fd120da066407681e080eb0114072816b01ce0034426860d092201d2073c093001602444d8884d0c1a3bca072c4cf008a)) (q (ReplayFast.packedGroup 6 0x3c4169840505c9002625284a10bce128c016849f00123afc056400988f6001c13d80170062004c251867108aa193c02382811c8a01540278697001210ca027d3810d61011e00380130c9e011c7228901009e1ac4078824d05a60202027c0170026015401884550c9e1a5c67184050709011e00b864f008e001c3074047872618f48fe860d26a5005e0168013094600c40038455009e17b416c8459002e011c6c0855d03c60bec4314047805a004c2518046809f127c25180ac808f0c6c00384550d321a6c0bf831d009e005a016c5e7005900be1a790fd0b361572016c007005a006402893cc805b0164003827b008e00bc031867108aa00c43278d81002643f42ae838f0a26127c251893505f600b407440638062011c6c0805909460bec275402f8062011c6c08059000e193c23e86b1005e19f4275402f808e00c46c08559005e086a023c059000e005c23f849f057a074c10481c9008e018c0548335240a18d40ca873701da1c3c26881cd039e07548fe81e881531a3434584550152036c85980810842091a06dc0f10d1a19c422a849d0932430404091e105a609340f740a9839203c43468671057a15f4054849d2182020416991ff03aa09340ca81cd03de0a1410a40a98d1a18f43388489216602041698f410b4d01e607891ed0101016624f84a300b21af4056850f07ed016628389a2802712940098075006201e46c085550aae11540cc84a30ce2193c44c939f02860164285850f012e1b8c0564097816e030422440598c9e19c4018845500f2066444c81431b0217ac0038059063a039413d81b080b301e43278671006211540cc8899028636042ab939f0232015c02c4079894a128431e8fad094644649c040318c8a00c48fc807880fb2eec5f38beb0b9a44ba03cc4a300fa00c415882af00f101f625280310562048c0be807d055e08140298715069501f6252849f015901e603c84a502323afa018c07d055e0ac404b808d006219040d8837f06da001c27380a8812f0abc03e800708fe255404b90df08b2356c26c40978c9e1904003847b00fa129425182af0562137c32286710776255404b86b10d9a08141588641036202fc17d832b06cd025e1578d7c80fb0abc003805b051d01e600384550bda029416c80572799005e72280df00f1002625084a3002e129488c849f0012050c158864f01b60bec04b89b9227201f4056c069013101f60d78025076d00b618780ac805701f40168017004a00ac326857108dd036e0a182b1005619c40f640ad8f1e209c04cc3ef07b901f603e88a0812f1184158846b01e2166a03ec40d056200ac012802d08c2005c257807d02c61934078819901b50196326836f0289007e04b823d00ca007c366833d01c6037404c80ad01c21464335868b0c9a4ba432180b0815b1a2c02d910d102e06c41c140998d16001c04c88cd03fa094483d401f80ca146400f821b1a5a0b3200fc66b0366007c1ad8114803f019419e80e301c2007c09f814323da213200fc065015a19ac28c828b003e1192145c065067a038c2f186cd0c2506ce3228f82815b019428c896f0d9a08f40d983990aaa3e0a04bc0650de101ee0e380cc80cb08f40478027012200540128029011a024c05b800b06d60f941f982a304a601ec09080ad10a2000474a8fbb1f163e7c06989c5032200d42e480650c023efa032ce4304363e6c7dc806508220a2c04b40ad811a0a8c00385e3004e4f340f5836b0d9a182c05683f3001619ec40490f3242250148a042a3816e005401385e3047a01ec44782a310ca086c093436b816e25bc11e844886cf002c0498091011e0e5c1ea906a86ab15342d6835486cb35046a286b086c7075c20c435f821e40e21a0d21f0039088611089c903862742110c1bb04410ce6908801c864b01ac19c801c836b15341aa406b895200de0da89f900d628044ff89fd006e013400e41b580d628044ff8003137a202434186ed13e606d44ff806b1402194c3418639093e0072035c9ff00d627e40fb8324867b25bc02480c8864b000c55681b58bae27f2035c9ff036a01aa15ac0050ce906d6915890b13b2039e002867a80d727fc0da80e7009a2764153865700d649244f9406b80d60c92073c1b513b227fc07380a2836b27fc0da89f50172007415a89f1014613ec0f5833d138e17846a9433d817220fc2f580070d9a25bc02494090192111426342b5907e1bc20dac83f0de227fc002883f0a3227ec32a8675101243cc026801d09e21b3434384c90d1627c405181eb036a271c00381fd03fe233417d861d0a220ad41528d8084eb153413a81f70b5a36ea01bc003067a176401b806906be27c201bc33d0bae00dc0e18a0c806f14fc01b83410673070c4f6403780060ce487986730a7e00dc0f58362806f4d8401b43638e3e131a1afc1eb26c10cf6001868506790d06001867320b60c9219ec6530c71084669f821100450ce632988d2834b140408bc113006707dc15d840300661d6203fc07f144503de85084d30aee0a5c0f586db278209e203fc1170c960ce419e85e7140601fc31e81a480ff03dc2f7833d0bce045c03f8041144e17c45108a031d16198419c864b22a2167c18181a58a8e0692181c68d22064fe203fc339067a01fc2f380f70bde045c368864b109613e49548613144e17c45108e8b06064aac2a9915f03fe) (q (ReplayFast.packedGroup 6 0x1dfa09bc05908e104ae02c8d1c82470164385411980b24692085ce8902d200c2078c009098d03be2f9807e80ef15f41c682bd058a0c0c94f807703aa0b540f781c9050a1ccc0ca82150396074412881e881db11740cc40e98bbe21ba072c4390cbe1a2c3258e1d089e180409b941281c7107c70e40db81b606f40dd8bca81b7042c50440bd8cbe4c1a053c5e303cd027e9248c668113022c0448ca08117022c9248c6c8117022c2508c148117022465085bb0cf620243e9808b192e07dc4ab8c9e81172f4402681c31921022604484b1009a324452781c717a1022664b8089094631b2044c467011204ac045408988ce0222045c6d1095a30541b085b90066043c527808b0c162cb2045c5b903ee24f464f408998da044c0958ca1002224e40028269059619d434786ed1011021e0af84170826179421d84c70c962e6c1fd84070a123db489881831fed02163368e4a810714240b94065884206a2031c5ad23bd00c601b82a905f600c45218099023a0bdc0268a670bae297a02cc06300b2000c03280831045019602c80030cf62024360808480c7018c03289a1009a0392032c05900060194041c1870fcd019602c80630022027c05e87b7010e0224032808b13560a24041880881174bd402c8003011602248ae86bf209d019602c8011013e02f43db80650c2e189415a880921e61b0405391e925e9029e031808913564dd4460406580b2004404f80bd0f6e022c04485d30bde01944d580a710120a22053c063010e0224041c6c106122302032c5e500b20044041855325ea4aac06d80f3014e019205ec0630116022488889ab009a03a204fc09f00b202b600880a9809a007a04fc0a910121b0404f40a980b2000c33d409f9fae2302042cfd71195018e044808700c6446c455406380c623c4026808480c707ac031808583ee23d2031c0592492238c2b581bd108901660428059108a018c25481bd11e101660428059094a03ba02cc085013e223402c887301c61c9204fc06305de26240314085810a016404f81c310f9027e042805900c606ec261883a810b07cc14d809f010e0214044825f0e921a040e181bb11f602a444e883d096e225204fc1f300b2027c10180ad037602f2056c06300b2022c04284bd05de4cac2628da9202e3d3466489012402054c48a806f04f9027e14d8087010a022412f825b0e8a1d2431090d30d02027c15d81c311f6042449d804d21be0332054c2a7010a022414d81f304b5016603184a301da0164054894f015a259c47481c710a902a603180a90d96182c0768059129e021c04288fb015a1c9423c889681df021c04288fb11c502a602c808701160214054897f024603c44b140a9815203bc02c8119019a048e25180628233259c056c087011602b2078c81b0f761b1c47d40ef80b2021c045808901de1fb43f586db0d72046402680f109ee256c70a85d9087a24fa078c059010e02244748309117103be031805901de046402680f08233021c04589771036127c4ae40f1810e022c411896b103612d44a940ef80b2018c04380850f761b1c36d804d01de208c4b584f7031a12d42618e2a81df021c04488ff0612232a054c0a90386243a054c1c300b2018c043808b010a23a44ba87bb0d8e03c202cc0591156070c05480b900b20072074c1c3133102a602c80e911a90166074806300b203bc05484b5133102a605480b9021a12f442d40ef80b2021c0428119017203bc066411981d2021c04280ef12c5016607481c30992018c043808500b23f5c3b6868101e323ec0de88e3097a2112077c6fb1fad03b6254806281d3021c04480e9119623fc184876921a6070c4c6804d214a2682074c0e90d06018c04380851fae03bc46085d7128203b2077c0e91fae22ac02681c3003903a6031808701160214044876b0eda19fc340882322221edc47d80e901db128c45a40e980c6021c04288fb01d223d44a981c3096a2612074c087011217ac43281eb223503960e1898c80c7241c03181c31325018e02689a5137e208c3f686db00c5038e86992c281bf06bc28f40db9fbe18d205ec86910c2021404488230e8224da056c81b0f761b1c04288fa81532bb47eb40639fae233a02cc8e9121e02e44784055802200142294051800e10d2027c353175d011e251800900221294018c49f013100be91f8280802f0024008401380220262007c0ef1149002625084a50c9e115433880310026002400784a3002e0c6c016c49302fd005e1bf85b6801f129400481eb0026128c018800f1b02005c24f854b05f613ac2468e1d013214a422582610f1d005e22a867100260024252800f0062193c6c080170e2a1aac2c8802f03ba081400a8053126a142c25284a305f6141c01886710a4200b421382e122623d0c7d4402d891a0b6c2e889b8802f003c3278671001211540ee801325120812007c4a50012004c33884550c7a1a6c007802d0902005c402831c805b002425284550d36004c24980f1005a20141699079063900b6007863d0ce20c7c2d340178d1a18f433880bd1a2a03c424082d305ae0b02007c00f0d361a3434584a500120af422a838d073a0e7c860929f002e127c18e824723fe124431a84932302072416280f1057e0654169841301da0b940ea824d04d63aa40f780d70db9005e22a80090d364a240098385253e1a3486084a50926) (ReplayFast.packedGroup 6 0x17ac1f0811d23f203cc954802b00ea136c0be804b011a2144a0140758bd647e4368910901e61934256866306922e6486487751bda0bc4009849d26d601e406540298aa6155425681a8803f003c00f80090051007e026800f0012007c4d34029809a008c0c180750052024c04092f503d6070c0c54093973a17645b740818e0a19641898081052e48e4743877b08d2021687993f28103001c95485eb029e001c95485eb04a2086c23b80e10d6501d6054800e803f05dc0268023001e17ac03a801f005101f690882bb068e17640af4075a30a04d4036c313000e03da014d3c7174205ac0ba8c86804b09fc8bb82fc801f004400992a90bd60bcc0128705043a003c036832907fa1b3433481870052015c321846108be1b8c1f04029a552004c012806d05e6004410e8705001e0ca433483fd030e069c4b787c5008e1a2c014864d069e0e641618461020e12bc08e406d85e6087400680110e0a003c8d0823f00da417c042858120c210b4200822920a100a695486470c761914a2982b323f203fc09887cd20f90096179801100264aa42f5864d0aa64aac97a8e1d0cda4f8c0798329047e41e482f921700161b8c182810301f23fa40c08fa480274aa42f5864d002600a401280bf018e06b40d7853322f6020403a807d002208fc1798219001a417c042855301e60c12042c3e70e0a1604830407d8c9a13a40cd8553043501d636886631bda120c39d81990e4100960148013009a00942a993e30a7a1a3407640258052004c9548045004a409c2aa8029255201d40088329099e086c179842b00d901d600485eb000e4aa401283570c064f34267840527b50096014801325520094022c6d10cc60bfc10d848d0e760cac1764025a552086c012802900260cac0cd4025809a0092014c007255201342f580a7003e14ec4b780110e7608641938439089e1c140078401004a09e2009c00700250096008817e802701140098983004a01d432291f9009a00a400f80470a760edc0a140758bd618eca1686cd0c8a0f8432081db035a158c200826c808b191488491f880534aa428c821b0d9a050405e82c300220bcc07c810a804b004c954804d004a007c15940138bd6191407991f90c8e4aa40268013011e00940148093017e0304159853d0012205411e8382802717ac32283e103d603cc8fc82a50a26013400984b1008a0bcc2b1800909b20dbc167877522ee4574042819508ee0a5c03e84010c0e0b8c03a407d8a2614bc2178075828a1c1403e819d208215040ec4045802612c42f5864501e647e41f086412552011415981b1024204fc30d404585620044194848905720874036401383660bec00982c300ea011407c80ff00220ca411f814d0061004e02680f1002506ce2f5864501e647e431d8641009a1b4496684ad05fe0bc426c836f059e25cc29682ac83531f3489c4195854219220c6c6852405062e00e8cb103c231420c1cbbb0bb22f9a0bfcf5705e60494006416b98c61764661414fa226053a0a2d0a701cd049638282650426070c57f409b813608da08fc00502a503a634387a281771b440b540b5838600b2057c145005901ce0fc80e8805b00b40578bc1017601cc0088bc680e700b403980af003e2f02016c0b5178e2f240168bc3023e07ac2d893611689047e03980cd1792047c28a8bbd0a2602d45e3802d024a00445e0867101461c7c2848d230fd237fa092c02d17922f1405a8bc70d0601cc0118bc3240e4734404411f816a2f1c5e4802d178616c44d685c4815f07dc05740b580e609dc06640af805a2f0c2d68bc512ae1ba42eb8685049601ce0268bc103ee12a45e380af15e6039c40487d3009a2f040168bc30b5201ca057c4a9178e01345e0802d024a2f0a016c02d178e02bc026858a80e7255c5e2402d815e130c5038661097e2e8c5e2804d1782135c03985b903ee255c3ed86c9046e082c01640af91ca05fc28c8bc1015e2d1405a8bc701ce202487990a4816b2d144728519178224d44518bc50bce152c54580b5048502be472817f0a322f045798011054e2f1c49a8bc50bca179c5d98a8b015e07e4262811f1a1505fe5e28bc90d06008c5a28183178e000c6cc93610bae07ac0bf418380463a2c4728b4503062a2c0c584d30bb2175c5d98bc100964aac97a802b0e75062e0f592f50dad060e2ed84d303d607e40bfd2f5178100b65e286650c9623945d1802d178205fc21e83eb031649420bfc023096500b62f1855325ea392c079802d073a13640b641798a9a16cc32e823b0ebe1f7486d9311212902ee02684b1003e4cb2057c685154e02bc011807b139a13b48699245007a28f2057c2a7057a00445e38bb3151600f45e081f91a1612b408f40578a7615ec3e8403d8152004433486cd0e760bfc0bf80af0e0a0034026805706b2060c0b1802310c6084c0f58b23007a413202bc1830152178c326835706d2223c3218637285a015c0bc86cd01761f443e280110e760bfc08541798bc60d5c4478369102e14d4029864d0c8618dc02b80a902f21cec2474187a85a03220c1c5e30cd24424345864d06ae0da432193ae82ff178c0c7821b015f02bc28c4173817645349c34163809a007c00884a50946026202bc05702c505a681d829f1db1058e34592c682bf051c5b241538dde185431091b6828b070c0664143a1924bac159405980b2)))) (q (q (ReplayFast.packedGroup 6 0x1a7c352861319fa01d42cc805f19b101d667e864d0c960c6a033ccf90072338434f864b0c9e1a94133849119e2019c20b8075098e0e8c22283b90c2633f4676800b0f3a1e4c3c88ce9050e068c06b812280eb19343278441087a00ac1c0804f809e33f2038c039034604ac08c82871b91016e01c864d0d521a940eb805a80bf00e4115822919c1016e02e8202805f016c01c864d0d52193c352820306fe1ffc1c48405005d01660388231009f013c2048cf0809f0e941d48cec8083192c01d8e1e807f1e44091403b802208fa01cc03918a900ae02784a9009e00fc01582ef01dd00ae015803b1d16013a01fc04f027200ac01dcbab03863062015c0410cb201d4027800104fa16b4015804f000209f40fb84b3175a45c45af402b809e000413e80410056094c2be85f10bee4f644928b5f03ee16b432c803f0a82439c07a9189053a064404d81bb05ea00ec9ff4041809e017c0208c3100ea04f42eb851d0bfa018a015c04f0002010403a827d00f604f41aa8aa510ea16b4027888103ee080c09786d1005629c403c807f021a3e42015c1f70056084c02c873f250601f41224059862a0a9c32c854d1a2e438c415882d03f607c42b090f323261c0438185891b6203ac414833f0296064c02c407d81d617e42fb814b026d01ee03a813d150e01ec1aa827c80f7000402740798c16013a020c04f0002010203ac693009e000413e807500c607dc3ed86d905761704261851680eb013c000827d055201be349806303ee3f0a02fc00104f9013e027805f00de0b2409e855f002201040738809102615cc2eb8c31175a02cc5af406f809e01bca26827c80df013402fc04f000601bc13e8075004601e402f80090b85017e037827d00ea008c027807b01ce2024879859500fa017a03cd293065e030a03ac04f00ea01bc13e813d00f6039c0548809100e43cc2b9862900f2194c04085db24922a641bc850f2592083c53c408184fa2a849248c0500fb07cc7af90de80f7004402740799862176c552407580de09f4007807500ef12940784075809e0094073880921e60a3406293f3053101be027813d0022039c404922b00de13b41a185d70dda0024602406fa89a013a02fc4fd1539014e28080d8809f013c0208c3304fa2d840298c13027a2ebc61780b309ee4832029c06f161e017c0268c1d09fa014c551813d00ea2fe42f08755054e4b2c551407596c201bc58782a700be013460e84fd00a62a8c03a8c331bc230ba03ac50900be24b428c848a80df2ebc0298aa300be02a40f98c33053615045b0405f80a62a8c346813d04fa01bc60384570a0e4c9427e8503183a2fe436a830d00bd014e0278259185e09f42eb8009180e0d345b0404f809a013a025c02518f6014c025878880a7009421c8c7a8097009463d86cb0c1600b403d8a3c806700940198c830d96012c30580330f59012e019802d019a2c8402581c71481012e4af80251906157c262804102f20a0c63f8575187900ce0258025099a00cc005855f0046014c2ea893505d1014e8c28b9c809712c44e240338abe014c019804b00820d840db825d15d1014e01291a8806700948d486cb0066182c91840338abe008c025804106c200ca025c4c5138900969248025015d011634486210d0a0d1c15b403d93a6176c52e4025887a01a40f580b9007a011436c881301ce009201ec06903d600f40268003155e054a022d211025100f6026803d06e20aaa01ec0110cd214ac1e38447019100d603481eb01ce2024879800500f900ae04e868f04e900a63438f74804b470c221401ba87a0ce2000c0010da2178c01e80bb0c1612b430480250036489401483e68037009400d80bb0002178c1f1803d009a193401a8509033e0ddc49885570089009605d86d1095a00042f183e3007a01340b98025006a4a0434681511ac600aa01ac01b009a0cca015c6d1009a178c22485692711006e05d86d1095a182c02680ef01761b442f180010cca12b400d803d00564a04305898907c618249dc803500961f3489c80750a6a01342b4845b00a6128c67f837d232e01dc2d983f502d208d42c3816e80ef013412440758056000494085e30da202ec3058665095a182400d93b913120f8c01a8871007a012c02684a300460a5c326836912620d649c582ed061e48942f782490f1e071401683ad0419012e32685530b4601dc0b640358c9a0b5c46b818f05a60e3c94f84e8805712b42f1800109621b443eb803d0c26108c05d80250c0e00a600085e307c619346fe92f50aa61d341fc837d04020a540b6830a804b00042f180251bfa4bd4251910a804b000401e85e30da2184c21186068037006c88693dd092e4f6a000c4a3005618f431b86d105fe1e5c05392a90aa6086c2aa8643009a094c02583e5095a1f3400980250c1a12c41e6811d05e2098c003849d00524dac0ff826f0656136c29a885100023ef47d78fb90522033c01a8087032e454a012c02b004a1b440258431231e029c31e85eb04ae15c413985930715012e026802b0c7a128c01285110bd6001c5cd40258bd61b44003802b0c7a193404180a723f6183431b82ff0aa6190c0098025079a1fa439981ab0e7500ae00386d10c9a128c015868d0106012c4c482ef00e9012e368802b0d1a193404184a30bd647e4256868d01e60e0c0a18292805702ec4c482ef0946) (ReplayFast.packedGroup 6 0xd600880e71012005c0028035014607ac6c68161023d00d6012801101ce202401a93c70ae500d600280170022039c40490f30046437c08484fd0681006e2508076802f0134002c0050036005c01280390021001600d8035002e000c00290c50082010c08684a50079010e00b8035000626f440490f30576127ca1e40418386106a00dc035004a001427e8041000626f440490f3006a005c24f801a8083127c654403981ce48ac002831907a213b201ac003004a00e400b81470006001463e89bd006a431201cc01702cd00d60028ab7008600b200bc003004a00d40028017028e31f201ac0070bce00d403d8039087a01a201cc1eb004a10f400189bd10121f4c00282c70072054a01ac0350022000c0048254806b004400189bd100e423401a830f21ee144c012804100760cac39982e31a460b7a01ac025008200ec00184fd000a4314004803507ae0f64022852900ca001c155845d0ce21a342f3813f25da47f4030855d00ba04b41c740458bce1a340038003218a002401a850900b6117433882af00d6184402e4041800644a4020800500121b8201cc003000a00e49b085371725009605680250d16011421e806900a2080a022c0ad008a0044073880921e60094023801a808b0094023801101ce48ac3358025008a00ec0748163004a2abc2878074808b009428384f300ea01a2020d0ef10121d9491081be805348440f580410145001600880590022022400280e710121f4c02281eb12ae00a461e8005288501160348029802200a40048045087a008a022c08b0022039c40490f3102600a40048025008a1bb40338c8481170044073833b1011019e5bb80b300590166004802880ab0e8401d40298022039c40490f3214a00a402a81c314ed00a600880e710260164186808b0052175403885d70bbe157c20d8ad501662a0a014c08b061a0044073880900521a340334029805200ea045c01101ce202487987d3000a01a40f5808b0bba20e2045c011000a01a40f580e7101243cc3e988390bbe29ea02cc55f00220164073408981ce202491090f3000a0dec28082dc80eb0c3403a4087810e00c40dd8be0810f12ac8d740838cd20b42040c1130d89006600c80a50ad900be017865a80ff00bc058407d805e03ea03dc02f07a501e6017859680eb00bc2e74071805e05ea035c02f03c9019e017840e80cb00bc4984061805e43f202dc02f0d61016640490f30035015e01786430761013e284803a807f177c6f9403b807e013401d8059009e130c64a404f80ae07dc027803b00b200fc25b84c1085231ac20a802a809f016402b805b009d00ee02c803b007e12a4018405f86c200aa02cc05f004a004403080e70112056c02d809f01ce202401280890d060162030c00500be051c016405f807e12dc030806903d6017c00880050076510c5154061807e12dc017805f00220014073880910d6204c01f850b007628244e7806b0166022c00385ce80bf00fc026803f007612dc524405b809a00fa01dc03b093e00fa01dc057007606ec5e7403b807e14fc134802501121a0c87793f1101200ec02cc6ed16e100ee21f803f007600140a3804d18cd015e254803f81b612c401f8bcb179e49240168011179a039c404837500122a3201fc1c3191e0044073803f0112056c00e403f815a00440738807101232341348c890bae04042a7803f0039013e64a85d719390106001941b0b4900fe1ac82108077492458d40398b8e31644ab8c60805f00e4112802e807300bc1df802f0d4e1aa434f86a509360d940c48e371a3500be01d802f007e00e4353869f0d4a184c2108441088a018201dc03b008218cc325819b00bd00ee319804f0c56010401f86a700ae3cf424682ed0075015e3528039005e110434f86130c66010401f80570e7a00ea02bc02f00721114020864d07da356c093404f811e00bc01f844500c90106020804f005e0164317862b0d3e18c402b9411043a009c10b4041809e00bc2208445007e108401c86a70d3e1a94257861300c21d8c020403b8c9600ea027c0390d4a1a7c30991fd0d4e00fc210802f0882111403085ef0a2600e432686a90c961a9402d8279009e002c00280650dfa35ec6d18d9f1b560cc4180404f9b7a1934325864f0dfa009402740618d86037a02fc2f31c3d013e2e28158805f00bc02c802b009e1934327802f0f0e00e46708cd5045e33f202cc489007d00be01f84890056016402f80391c1a08b40178db280bf00ac1d480391c2e08b40178dbc807f00fc03380390d4e1934325864f0c6201841c0831107f210f41d090c302fa017c69e81811b05017e01f864f0c9a018403386310c56192c1c0843d04e20d1493c805f046608b46de406180ce00fc02f806100560eac1d380390d3e1a9403886131ca2089c1168de327f636f2038c0391c2d018601c864d0c96193c7048061087a131c0b28d49031208b41138d1f1b5e0d8c6ea40618c56192c327863100c209c4263877702ca0374a1c8d4880c3192c9e4403f80ce017c01c803f1c2608cc730403f80721a9434f861307720ecc22283a30a9201d401f8e091c1a381419b84170722468c06981a300c200e443380711bd60b5c0ef403f80c2035403c84170466392471d879d03460a1c01f40798466394203ac2d502ae1e4a033c05f007238041198e2c80bf019c2a483b30072)) (q (ReplayFast.packedGroup 6 0xe00581c30005002e005804d010e110402f40038012001c00191850039002e00581bb0062070c0668005008600240128683009a021c03984c1003d002e0e180050112179c00480070016009c036802e801700140448009000e00a400e84ed009a434c04381f70575001e006800b0bc2001c03b804d006d002e003800d001601da006c00d000f001c04385d70089001e0268021002e4aa424b8007000a00642ea800f0026005441590f3007607ac13d92f508b6417410d84d922721dbc87f819a802b005c007804d000a4aa424b80070032046c00a801b003a070c02e401580ca009403a84d9002a0664053808f1a2d006e08982a9002e004c0078497009a1a4c0dc926500360d6458c92ab0f99005e0268693087600e4019804f008a176c021801701460214415803d0ace029a01ec5f10afa006c9398d170a2602b42d08054806700f40198016807b00e4026803300860c5c0204039800a00cc01c403ba42200a415d4037807a070c02040338bb60112017c113004900ae251849f00a100a60898010804f00248c24021895e026200fc5b90055006e22e803a803307fc00c40158c7e015a007c001001d003600f80a08017013405840098016127c004400b801202ec00581f5001a1404021400d8106024c00485ed000e01ea005c00b0a02004403a81850e21002e0048093017214040124009801601ac0348023008a115c59c810900121a4c463809d0646029c1e0922715ce1f9a005c08700460274250802b0b72088c0224009800a13f4014400580b61b34005866b004e00ec004800105fe0bbc00680050066006a002c6cd00b60014005866b004e00ec004800105fe0bbc00680470946005400dc05918f10036006800b0cd61b3400482ff05de000402d8528801b175c006805b0016002400e82a90cd61b3417f82ef004e00ec3438005049216b40378880801b1b342eb800b0cd6002417f82ef004e00ec002805b01d21ba403182488013009c01d8687001619ac002805b0d9a029c022802f010e175c004800d003a005c27881b5007e20642d586270bea00ac21d801b00424bfc84f400d808a00bc04385d7000a02540534009806e002c0258049001600bc0438045000a029c013803b076e085c01580090019012e0038dbe806f002c05480270076002c335800500b61b340308067006e0bfc17780150096016403c810f00e206e400e4079864a274c0aa8a0c80e335b40e382a9169501665c982eb14b9005600a81f700e201645a681c713f9016615492110eae17f402c8ab91ada275202cc7f900b2298a038c01d19560f7c5624015804607dc038801d019a0aa400a835113a101c62eb868700b2365c1924059838e00b41af92fc806f019c01b401b80b2005400d406780160a8400382ab0679018602384a3006f021c013800500b60114052806b238e021c2d680a6805f02a400540278a62002c01385e50d561b3408a85af01a2473c03e4027801602a4013800b0cd61b343ad800708ba1834017807923f5009e005866b000a1b34345875b0092351c22e860d030e0384101807e80170e54005401583f248443ab87510cfe46fc15480aa801b026c2d580bc8017001410f82f3000a016c059800c800b1b3430080610bf600142f38612800b00140138015040e002c06080b7011a0244030807100b6112407e8037098a0882002c0e3042e00140158e8b014a021c10185b920310016038805b01ca029400282fb094a02ba030c081095a0a5c038844f061e016c04582f900ce011434285d921420182045c081008a01c428c82410c02387409992fb261e156c1278203014a04ec80140818102113c1e18e1c810301c402d809680e3038c03880070cce0aac1db40718d9a1794300922480b702e4254843d013e01c40268087008a175c01d87c3061e006c0b891850102043402d84b7006101c625480b9007601141e484a9008a013404384a7268e1d1c0158071014e17bc2d5811080e30114015855f01721d1c9a3849f007617bc05385ab00e210f4045815d03f20162038c02b268e029c2d580b90076127c33485270abe179c0038071020a0c1c0458381047102be04380b1092a02ba05ece0b0fb21a5435a82e7263a016a028c4a5013101160288045037612ac0184045808a070c02840bb809a021a001c0032855021e00180868167000c092401f8006007a018c003006102c600191e68133000c04c40ad80061b4a053c0030e09029600186fc8147000c26540a18006167204fc0030b19027600180a08137000c1964093800610a2047c00308d1022e001835c8113000c982408380060c8203bc003038101d6001939080d7000c87a406980064a42033c003128d0196001896080c3000c484405d80062d3a02dc003187d01660018ab080a3000c5f34045800632c2021c003157501060018ac6807b000c54a403980062b5a01bc003110900d60018bea8053000c65a40258006321a00dc00316dd005e0018a848023000c5bc400580062f9c00181c31962000c5ce849f000602e401d86cf0106320a001c025000a005c01a80110ce600a400d8003002e007492480b48007005c00880e7101243cc00193f3016a0952014c01101ce20248798029006e4e4c40490f327e600b40ad8abc806f000c0a38a7d0bb62dda014c01101ce20248798673005200740de84a5006d) (q (ReplayFast.packedGroup 2 0x3600f81168017002c0048a0c8017002c21e81490a51002e0158bdf005a043c5db84ff0319000e00180b509520332004c4b1000500060008002800f12a40014005895a000e015800b000a001c00180250d06004400481a08007000c00380528007000c005c005006a1a0c0168007001215dc36c93f300b9) (ReplayFast.packedGroup 1 0x280010006002c00380092361000e003802b000600ac02f80230019002e015802d0016001402f801f0349)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35602 : (runProg 6 (evenMask 217) (s35602,get4 s35602 0) p35602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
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
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h64 h78 h84 h87 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35602 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,Z7501,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4825 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨(R u120 Z2856 120),(R Z6494 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z193 u84 84),Z4236,(R Z7842 u116 116),(R Z193 u84 84)⟩,⟨Z1128,(R Z5228 u93 93),Z1128,Z1128⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨Z3124,(R Z6729 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4456 u96 96) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5442 u96 96),Z1461,Z1461⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6026,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4648,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1759,(R (R Z5562 u93 93) u117 117),Z1759,Z1759⟩,⟨Z2620,Z6248,Z2620,Z2620⟩,⟨Z3620,Z7056,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,Z7572,(R u65 Z26 65)⟩,⟨(R u20 Z971 20),Z4844,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5693,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2944 57),(R Z6536 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z270,Z4352,Z270,Z270⟩,⟨(R u120 Z1224 120),(R Z5254 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5837,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3202 126),Z6756,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4494,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1578,(R Z5469 u117 117),Z1578,Z1578⟩,⟨(R Z2427 u43 43),Z6072,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z723 7),(R Z4679 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1814,(R Z5586 u93 93),Z1814,Z1814⟩,⟨(R Z2662 u116 116),Z6356,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3703,Z7120,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3997 u96 96),(R Z7621 u116 116),(R u1 Z42 1)⟩,⟨Z1041,(R Z4864 u117 117),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5716,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2960 121),Z6602,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4399 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨(R u108 Z2286 108),(R Z5865 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3234 u64 64),(R Z6796 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,Z4536,Z531,Z531⟩,⟨(R u1 Z1677 1),(R (R Z5509 u93 93) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z6130 u28 28),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3527,Z6920,Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4716 u117 117),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1871,(R Z5611 u96 96),Z1871,Z1871⟩,⟨Z2725,Z6398,Z2725,Z2725⟩,⟨Z3753,Z7179,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R Z7740 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),Z4893,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5749 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),(R Z6702 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4430 u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1384,(R Z5423 u93 93),Z1384,Z1384⟩,⟨Z2321,Z5986,Z2321,Z2321⟩,⟨Z3325,Z6820,Z3325,Z3325⟩⟩,⟨⟨Z586,Z4584,Z586,Z586⟩,⟨Z1726,(R Z5530 u93 93),Z1726,Z1726⟩,⟨Z2573,(R Z6194 u28 28),Z2573,Z2573⟩,⟨Z3575,(R Z6990 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z4803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R Z5641 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2792 62),Z6440,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,(R Z7322 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,Z7513,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4830 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z5671,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6502,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5236 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5817,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R Z4464 u96 96),Z440,Z440⟩,⟨(R Z1471 u30 30),Z5448,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2382 126),Z6034,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z6854 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4655,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1763,(R Z5567 u93 93),Z1763,Z1763⟩,⟨Z2634,(R Z6256 u28 28),Z2634,Z2634⟩,⟨Z3644,Z7062,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7588 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),Z4849,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),(R Z5698 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6548 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4369 u93 93) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5261,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5842,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6762 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z499,(R Z4500 u117 117),Z499,Z499⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),Z5482,(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R u107 Z2434 107),(R Z6094 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3458,(R Z6891 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4689,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R Z5592 u96 96),Z1828,Z1828⟩,⟨Z2668,(R Z6363 u28 28),Z2668,Z2668⟩,⟨Z3710,(R Z7134 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R Z7645 u28 28),(R u65 Z62 65)⟩,⟨Z1049,Z4877,Z1049,Z1049⟩,⟨(R u104 Z2078 104),Z5730,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2964 121),(R Z6622 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4405 u93 93) u117 117),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1363 u28 28),Z5297,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨Z3260,Z6806,Z3260,Z3260⟩⟩,⟨⟨Z546,Z4552,Z546,Z546⟩,⟨(R u65 Z1694 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6138,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3533,Z6926,Z3533,Z3533⟩⟩,⟨⟨(R u16 Z783 16),(R Z4771 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1879,(R Z5616 u96 96),Z1879,Z1879⟩,⟨Z2735,Z6406,Z2735,Z2735⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4035 u117 117),(R Z7753 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z4900 u117 117),Z1105,Z1105⟩,⟨Z2145,(R Z5764 u117 117),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6712 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4439 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5427 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2345,Z5994,Z2345,Z2345⟩,⟨Z3331,Z6826,Z3331,Z3331⟩⟩,⟨⟨(R Z593 u80 80),Z4624,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1739,(R Z5535 u93 93),Z1739,Z1739⟩,⟨(R Z2582 u58 58),Z6202,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3593,(R Z7000 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z4809 u117 117),Z859,Z859⟩,⟨Z1933,(R (R Z5649 u96 96) u117 117),Z1933,Z1933⟩,⟨(R u126 Z2815 126),Z6448,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,(R Z7353 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R Z7522 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),(R (R Z4834 u96 96) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1990 7),(R Z5683 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6512,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5241 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5822,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3182 62),Z6742,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4468 u96 96),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1554,Z5453,Z1554,Z1554⟩,⟨(R Z2396 u78 78),Z6046,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3425,Z6862,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4666,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1787 u43 43),(R Z5572 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2652,Z6268,Z2652,Z2652⟩,⟨Z3651,(R Z7093 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7594 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),Z4854,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5704 u117 117),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2952 121),(R Z6568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4376 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),Z5266,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3210 126),Z6768,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4512,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u16 Z1614 16),Z5492,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2439 107),Z6104,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩,⟨⟨(R Z754 u80 80),(R Z4696 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1848,(R Z5597 u96 96),Z1848,Z1848⟩,⟨(R u20 Z2675 20),Z6372,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3733,Z7145,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4883,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2100 57),Z5736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z6646 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4416 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5303 u117 117),Z1370,Z1370⟩,⟨Z2304,Z5964,Z2304,Z2304⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6810,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4564,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u65 Z1701 65),(R (R Z5520 u93 93) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6162 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6960,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),Z4777,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5631 u96 96),Z1894,Z1894⟩,⟨Z2744,(R Z6412 u28 28),Z2744,Z2744⟩,⟨Z3775,(R (R Z7255 u28 28) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,Z4046,Z7800,Z141⟩,⟨Z1116,Z5210,Z1116,Z1116⟩,⟨(R (R Z2160 u44 44) u58 58),Z5769,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6718,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4443 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5432 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2351 62),Z6002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z6832,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z609 14),Z4631,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1746,(R Z5543 u93 93),Z1746,Z1746⟩,⟨Z2596,Z6224,Z2596,Z2596⟩,⟨Z3608,(R Z7036 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u26 Z873 26),(R Z4815 u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1945 u40 40),Z5656,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2836,Z6460,Z2836,Z2836⟩,⟨Z3820,Z7364,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7529 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4839,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z5688,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z6527 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z261 14),Z4340,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u20 Z1187 20),Z5248,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 Z2232 107),(R Z5828 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3197 126),Z6751,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4484,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1566,Z5463,Z1566,Z1566⟩,⟨Z2417,Z6060,Z2417,Z2417⟩,⟨Z3437,(R Z6881 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),Z4671,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1792,(R (R Z5577 u93 93) u117 117),Z1792,Z1792⟩,⟨Z2658,Z6292,Z2658,Z2658⟩,⟨Z3670,Z7100,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3966,Z7605,(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z4860,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 Z2067 104),Z5711,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2956 121),Z6592,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4391 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5273 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 Z2282 108),Z5855,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3230,Z6773,Z3230,Z3230⟩⟩,⟨⟨(R u107 Z523 107),Z4526,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1666 1),(R Z5499 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),Z6120,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3521,Z6901,Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4707,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5604 u96 96) u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u20 Z2682 20),Z6380,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3739,(R Z7156 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R Z7716 u116 116),(R u65 Z70 65)⟩,⟨Z1080,Z4888,Z1080,Z1080⟩,⟨(R u121 Z2117 121),Z5742,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R Z5418 u93 93) u96 96),Z1376,Z1376⟩,⟨Z2316,Z5978,Z2316,Z2316⟩,⟨Z3319,(R Z6816 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z576 108),Z4571,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1712,(R Z5525 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z6969 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),(R Z4799 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z5636 u96 96),Z1902,Z1902⟩,⟨(R u62 Z2780 62),Z6422,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3782,(R Z7270 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z189,Z4224,(R Z7821 u116 116),Z189⟩,⟨Z1124,(R Z5223 u93 93),Z1124,Z1124⟩,⟨Z2171,(R Z5775 u117 117),Z2171,Z2171⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6723,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4450 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5437 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2360 62),Z6018,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z6841 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4636 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1755,(R Z5549 u93 93),Z1755,Z1755⟩,⟨Z2611,Z6232,Z2611,Z2611⟩,⟨Z3614,Z7047,Z3614,Z3614⟩⟩,⟨⟨(R u26 Z882 26),(R Z4820 u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u104 Z1951 104),Z5661,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2843,Z6484,Z2843,Z2843⟩,⟨Z3824,Z7385,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7502 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4826 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1961 104),Z5667,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2857 120),(R Z6496 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6732,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4461 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6028,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4650,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1760,(R Z5564 u93 93),Z1760,Z1760⟩,⟨Z2623,Z6250,Z2623,Z2623⟩,⟨Z3632,(R Z7058 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R Z4845 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5694 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2945 57),(R Z6538 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z285,(R Z4356 u117 117),Z285,Z285⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5256,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5838,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3203 126),Z6757,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4496,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1579,Z5471,Z1579,Z1579⟩,⟨(R u107 Z2428 107),Z6076,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z6888,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4680 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z5588 u96 96),Z1818,Z1818⟩,⟨(R Z2663 u116 116),Z6358,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3706,(R Z7126 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u96 96),Z7622,(R u1 Z43 1)⟩,⟨Z1044,Z4866,Z1044,Z1044⟩,⟨(R u104 Z2074 104),Z5725,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2961 121),Z6604,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4400 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R u108 Z2287 108),(R Z5871 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3257,Z6797,Z3257,Z3257⟩⟩,⟨⟨(R u107 Z535 107),(R Z4540 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1678 1),(R (R Z5510 u93 93) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2482 104),(R Z6131 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3528,(R Z6922 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4720 u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1873,(R Z5612 u96 96),Z1873,Z1873⟩,⟨Z2729,Z6400,Z2729,Z2729⟩,⟨Z3754,Z7185,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4028,(R Z7741 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4894 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),Z5752,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6704 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4431 u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1388,(R Z5424 u93 93),Z1388,Z1388⟩,⟨Z2336,Z5988,Z2336,Z2336⟩,⟨Z3326,Z6821,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z587 108),Z4587,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1729,(R Z5531 u93 93),Z1729,Z1729⟩,⟨Z2576,(R Z6196 u28 28),Z2576,Z2576⟩,⟨Z3579,(R Z6992 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z853 65),Z4806,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R Z5642 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6442 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,Z7325,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7515,(R u1 Z15 1)⟩,⟨Z917,(R Z4831 u96 96),Z917,Z917⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨(R u120 Z2913 120),Z6504,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5237 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5818,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6739,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4465 u96 96),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1472 u30 30),Z5449,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z6036,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z6855,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z4658 u117 117),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1764,(R (R Z5568 u93 93) u117 117),Z1764,Z1764⟩,⟨Z2635,Z6260,Z2635,Z2635⟩,⟨Z3645,(R Z7066 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7589 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),Z4851,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2021 71),Z5700,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z6560 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z296,(R (R Z4371 u93 93) u96 96),Z296,Z296⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5262,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3207 126),Z6765,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z514,Z4506,Z514,Z514⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),Z5483,(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,⟨Z2435,(R Z6096 u116 116),Z2435,Z2435⟩,⟨Z3469,Z6892,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z4691,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5593 u96 96),Z1834,Z1834⟩,⟨Z2669,Z6366,Z2669,Z2669⟩,⟨Z3712,(R (R Z7135 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R (R Z7650 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4879 u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6628,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4407 u93 93) u117 117),Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5299 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z5958,Z2299,Z2299⟩,⟨(R u126 Z3291 126),Z6807,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4560,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1695 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6144,Z2507,Z2507⟩,⟨Z3534,Z6948,Z3534,Z3534⟩⟩,⟨⟨Z811,Z4772,Z811,Z811⟩,⟨Z1885,(R Z5625 u96 96),Z1885,Z1885⟩,⟨Z2738,Z6408,Z2738,Z2738⟩,⟨Z3760,(R Z7248 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4036 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z4903,Z1108,Z1108⟩,⟨Z2154,Z5766,Z2154,Z2154⟩,⟨(R u121 Z3057 121),Z6713,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4440 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R Z5429 u93 93),Z1392,Z1392⟩,⟨Z2346,Z5996,Z2346,Z2346⟩,⟨Z3333,(R Z6829 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨Z1741,(R Z5536 u93 93),Z1741,Z1741⟩,⟨(R Z2584 u58 58),Z6208,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3594,(R Z7014 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z864,Z4812,Z864,Z864⟩,⟨Z1934,(R Z5652 u96 96),Z1934,Z1934⟩,⟨(R u126 Z2816 126),Z6450,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,(R Z7355 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7523 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R Z4836 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z5685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6522,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4324,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5243 u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5824 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 Z3191 62),Z6745,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4474,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1557,Z5456,Z1557,Z1557⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4667,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1788,(R (R Z5573 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2655,Z6272,Z2655,Z2655⟩,⟨Z3663,Z7095,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z3895,(R (R Z7595 u28 28) u116 116),Z35⟩,⟨(R u20 Z989 20),(R Z4855 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z2061 104),Z5707,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4380 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5267,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2279 108),(R Z5849 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3211,(R Z6769 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z519 u43 43),Z4515,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6108,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,Z6898,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4702,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5598 u96 96),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u20 Z2676 20),Z6374,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3735,(R Z7150 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R (R Z7695 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨(R Z2105 u43 43),Z5737,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3019 57),(R Z6648 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4418 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨Z2308,Z5968,Z2308,Z2308⟩,⟨(R u126 Z3302 126),Z6811,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4567,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5521 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z6961 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z828 1),Z4778,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R Z5632 u96 96),Z1895,Z1895⟩,⟨Z2745,Z6416,Z2745,Z2745⟩,⟨Z3776,(R Z7256 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4203 u96 96),(R Z7806 u116 116),(R u20 Z161 20)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨(R Z2161 u58 58),(R Z5770 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),(R Z4444 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5433 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2354 62),Z6004,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,(R Z6837 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z615,Z4632,Z615,Z615⟩,⟨Z1750,(R Z5544 u93 93),Z1750,Z1750⟩,⟨(R Z2607 u116 116),(R Z6226 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,Z7037,Z3609,Z3609⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4816 u93 93),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1948 u40 40),Z5657,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2837,Z6464,Z2837,Z2837⟩,⟨Z3821,Z7367,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7530 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4841,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),(R Z5689 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6528 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z262 14),Z4342,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u20 Z1193 20),Z5250,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2233 107),Z5831,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3198 126),Z6752,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4486,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1568,Z5465,Z1568,Z1568⟩,⟨(R Z2423 u43 43),(R Z6062 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z6883 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4672,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1799 107),(R Z5580 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2659,Z6350,Z2659,Z2659⟩,⟨Z3674,(R Z7105 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R Z7610 u116 116),(R u1 Z39 1)⟩,⟨Z1023,Z4861,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5712,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2957 121),(R Z6594 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4392 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5275,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2283 108),(R Z5858 u117 117),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨Z525,Z4527,Z525,Z525⟩,⟨(R u1 Z1668 1),Z5502,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2446 107),Z6124,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3522,(R Z6907 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4708,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u104 Z1857 104),(R Z5606 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2686 20),Z6392,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3741,(R Z7161 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R Z7732 u116 116),(R u65 Z71 65)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z5743 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z6666 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4424 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R Z5419 u93 93),Z1378,Z1378⟩,⟨Z2318,Z5980,Z2318,Z2318⟩,⟨Z3321,Z6817,Z3321,Z3321⟩⟩,⟨⟨Z580,Z4572,Z580,Z580⟩,⟨Z1717,(R Z5526 u93 93),Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6979,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),(R Z4800 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5637 u96 96),Z1919,Z1919⟩,⟨(R u62 Z2781 62),Z6424,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,(R Z7276 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4226,Z7822,(R Z190 u84 84)⟩,⟨Z1125,(R Z5224 u93 93),Z1125,Z1125⟩,⟨(R u108 Z2173 108),Z5777,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6724,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4451 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5438 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2362 62),Z6020,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,(R Z6842 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4644,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1756,(R Z5550 u93 93),Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6238,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3615,(R Z7051 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u26 Z884 26),(R Z4821 u93 93),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u104 Z1952 104),Z5662,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2848 u56 56),(R Z6486 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3825,Z7490,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7510 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4827 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),(R Z5668 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2859 120),Z6498,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6735,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4462 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5444,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2377 126),Z6030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z6850,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4651,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1761,(R Z5565 u93 93),Z1761,Z1761⟩,⟨Z2629,Z6252,Z2629,Z2629⟩,⟨Z3633,Z7059,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7579,(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z4847,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z6542 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4364,Z292,Z292⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3204 126),Z6758,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4497 u117 117),Z493,Z493⟩,⟨Z1598,Z5472,Z1598,Z1598⟩,⟨Z2430,Z6080,Z2430,Z2430⟩,⟨Z3454,Z6889,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R Z5590 u96 96),Z1821,Z1821⟩,⟨(R Z2664 u116 116),Z6360,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3707,(R Z7128 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u96 96),Z7637,(R u1 Z44 1)⟩,⟨Z1046,Z4867,Z1046,Z1046⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5726,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2962 121),Z6608,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4403 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,(R Z5294 u117 117),Z1359,Z1359⟩,⟨(R u108 Z2288 108),(R Z5947 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3258,Z6800,Z3258,Z3258⟩⟩,⟨⟨(R u107 Z538 107),Z4547,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1689 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6132 u28 28),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3530,Z6923,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z775 16),Z4732,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1874,(R (R Z5613 u96 96) u117 117),Z1874,Z1874⟩,⟨Z2731,Z6402,Z2731,Z2731⟩,⟨Z3756,Z7204,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),Z4896,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4432 u96 96),Z387,Z387⟩,⟨Z1389,(R Z5425 u93 93),Z1389,Z1389⟩,⟨Z2342,(R Z5990 u28 28),Z2342,Z2342⟩,⟨Z3327,Z6822,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z588 108),Z4622,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1734,(R Z5532 u93 93),Z1734,Z1734⟩,⟨Z2579,Z6198,Z2579,Z2579⟩,⟨Z3589,(R Z6998 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z854 65),Z4807,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z5645 u96 96),Z1924,Z1924⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6444 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3803,Z7326,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7516,(R u1 Z16 1)⟩,⟨(R u20 Z919 20),(R Z4832 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1975,Z5681,Z1975,Z1975⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6506,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4319 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5239 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5819 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6740,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4466 u96 96),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5450 u117 117),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u126 Z2388 126),Z6038,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4659 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1765,(R Z5570 u93 93),Z1765,Z1765⟩,⟨Z2637,Z6264,Z2637,Z2637⟩,⟨Z3647,Z7083,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z4852,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2022 71),Z5701,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4372 u93 93) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1248 57),Z5263,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5845,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3208 126),Z6766,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4508,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5487,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2437,Z6100,Z2437,Z2437⟩,⟨Z3501,Z6893,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),Z4692,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1845 104),(R (R Z5594 u96 96) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u20 Z2670 20),Z6368,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,(R Z7136 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R Z7665 u116 116),(R u65 Z64 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4881,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6632,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5301,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2300,Z5960,Z2300,Z2300⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6808 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z548,Z4562,Z548,Z548⟩,⟨(R u65 Z1698 65),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6148,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z6949 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z4774,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R (R Z5628 u96 96) u117 117),Z1888,Z1888⟩,⟨Z2740,(R Z6410 u28 28),Z2740,Z2740⟩,⟨Z3762,(R Z7249 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z5208 u93 93),Z1113,Z1113⟩,⟨(R (R Z2157 u44 44) u58 58),Z5767,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6714,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4441 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5430 u93 93),Z1393,Z1393⟩,⟨Z2347,Z5998,Z2347,Z2347⟩,⟨Z3337,Z6830,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z605 14),Z4628,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1743,(R (R Z5538 u93 93) u117 117),Z1743,Z1743⟩,⟨(R Z2585 u58 58),Z6212,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3595,Z7016,Z3595,Z3595⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z4813 u93 93) u96 96),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1942,Z5653,Z1942,Z1942⟩,⟨(R u126 Z2818 126),Z6452,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7356 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7524 u28 28),(R u65 Z20 65)⟩,⟨Z943,(R Z4837 u96 96),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5686,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6524,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,Z4331,Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5245 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z5826,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6746 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z470,Z4475,Z470,Z470⟩,⟨Z1560,Z5458,Z1560,Z1560⟩,⟨Z2404,Z6052,Z2404,Z2404⟩,⟨Z3428,Z6868,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4668,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1790 u43 43),(R Z5575 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2656,Z6284,Z2656,Z2656⟩,⟨Z3666,Z7096,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R Z7596 u28 28),(R u1 Z36 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z4857,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5709,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4383 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5270,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),Z5852,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3228,Z6770,Z3228,Z3228⟩⟩,⟨⟨Z520,Z4516,Z520,Z520⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨Z2441,Z6114,Z2441,Z2441⟩,⟨Z3515,(R Z6899 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4703,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u104 Z1851 104),(R Z5601 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2680,Z6376,Z2680,Z2680⟩,⟨Z3737,Z7152,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4019,(R Z7703 u116 116),(R u65 Z68 65)⟩,⟨Z1077,(R Z4885 u117 117),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5739 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),Z6650,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4419 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5309 u117 117),Z1373,Z1373⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6812,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z574,Z4568,Z574,Z574⟩,⟨(R u65 Z1704 65),(R Z5522 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6963,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z830 1),(R Z4780 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R Z5633 u96 96),Z1897,Z1897⟩,⟨Z2772,Z6418,Z2772,Z2772⟩,⟨Z3778,Z7262,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z163,Z4205,(R Z7815 u116 116),Z163⟩,⟨Z1121,Z5220,Z1121,Z1121⟩,⟨(R (R Z2162 u44 44) u58 58),Z5772,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6721 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4447 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5435 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u62 Z2356 62),Z6006,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R Z6839 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z625,(R Z4633 u117 117),Z625,Z625⟩,⟨Z1752,(R Z5545 u93 93),Z1752,Z1752⟩,⟨(R Z2608 u116 116),(R Z6228 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,Z7042,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z877 20),(R Z4818 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨Z2839,Z6468,Z2839,Z2839⟩,⟨Z3822,(R Z7375 u116 116),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7550 u116 116),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z4842,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5691,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2942 57),Z6532,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z265 14),Z4343,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u20 Z1199 20),Z5251,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2241 107),(R Z5833 u117 117),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3199 126),(R Z6754 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4490,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1574,Z5466,Z1574,Z1574⟩,⟨Z2425,Z6068,Z2425,Z2425⟩,⟨Z3445,Z6884,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4674,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1805 107),(R (R Z5582 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2660 u116 116),Z6352,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3675,Z7115,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3991,Z7612,(R u1 Z40 1)⟩,⟨Z1032,Z4862,Z1032,Z1032⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5713 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2958 121),(R Z6596 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4394 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5276,Z1341,Z1341⟩,⟨(R u108 Z2284 108),(R Z5859 u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3232 u64 64),Z6794,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4528,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u1 Z1672 1),(R Z5505 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z6126,Z2451,Z2451⟩,⟨Z3524,(R Z6915 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4714 u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u108 Z1859 108),(R Z5609 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2722,(R Z6394 u116 116),Z2722,Z2722⟩,⟨Z3750,(R Z7170 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z87,Z4024,(R Z7734 u28 28),Z87⟩,⟨Z1088,(R Z4890 u117 117),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5746,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6668 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4428 u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1379,(R Z5420 u93 93),Z1379,Z1379⟩,⟨Z2319,Z5982,Z2319,Z2319⟩,⟨Z3322,Z6818,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z581 108),(R Z4575 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1723,(R Z5527 u93 93),Z1723,Z1723⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R Z6980 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),Z4801,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z5638 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2789 62),Z6426,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,Z7309,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4227,(R Z7830 u116 116),(R Z191 u84 84)⟩,⟨Z1126,(R Z5225 u93 93),Z1126,Z1126⟩,⟨(R u108 Z2175 108),Z5778,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),Z6725,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4452 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R (R Z5439 u96 96) u117 117),Z1458,Z1458⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6022 u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3373,(R Z6845 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4646,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1757,(R Z5559 u93 93),Z1757,Z1757⟩,⟨Z2613,Z6240,Z2613,Z2613⟩,⟨Z3616,Z7054,Z3616,Z3616⟩⟩,⟨⟨Z897,(R (R Z4822 u93 93) u117 117),Z897,Z897⟩,⟨(R u104 Z1953 104),Z5664,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2849 u56 56),(R Z6488 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3830,(R Z7491 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7512 u28 28),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z4828 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1965 104),Z5670,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6500,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5235 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5788,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6737,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z436,(R Z4463 u96 96),Z436,Z436⟩,⟨(R Z1470 u30 30),Z5447,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2380 126),Z6032,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z6853,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z657 14),Z4654,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1762,(R Z5566 u93 93),Z1762,Z1762⟩,⟨Z2632,(R Z6254 u28 28),Z2632,Z2632⟩,⟨Z3642,Z7061,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7586 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),Z4848,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2018 71),Z5697,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6544 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4368,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5258,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5841,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3205 126),Z6761,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z496,(R Z4498 u117 117),Z496,Z496⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),Z5481,(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨(R u107 Z2433 107),Z6092,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5591 u96 96),Z1822,Z1822⟩,⟨Z2665,(R Z6362 u28 28),Z2665,Z2665⟩,⟨Z3708,(R Z7130 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4000 u96 96),(R Z7641 u116 116),(R u1 Z45 1)⟩,⟨Z1047,Z4876,Z1047,Z1047⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5728 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4404 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1360,Z5296,Z1360,Z1360⟩,⟨(R u108 Z2294 108),Z5954,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3259,(R Z6804 u116 116),Z3259,Z3259⟩⟩,⟨⟨Z540,Z4548,Z540,Z540⟩,⟨(R u65 Z1692 65),(R (R Z5513 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6136,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3531,Z6925,Z3531,Z3531⟩⟩,⟨⟨(R u16 Z777 16),(R Z4770 u93 93),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1876,(R Z5615 u96 96),Z1876,Z1876⟩,⟨Z2732,Z6404,Z2732,Z2732⟩,⟨Z3757,(R Z7205 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z4899 u117 117),Z1103,Z1103⟩,⟨Z2136,Z5762,Z2136,Z2136⟩,⟨(R u121 Z3055 121),(R Z6710 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4437 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5426 u93 93),Z1390,Z1390⟩,⟨Z2344,(R Z5992 u28 28),Z2344,Z2344⟩,⟨Z3328,Z6823,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z592 108),Z4623,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1735,(R Z5534 u93 93),Z1735,Z1735⟩,⟨(R Z2581 u58 58),Z6200,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3591,(R (R Z6999 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z856 65),Z4808,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R (R Z5648 u96 96) u117 117),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6446,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,Z7340,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R Z7520 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z922 20),(R Z4833 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,Z5682,Z1977,Z1977⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6508,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4320 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5240 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5821,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 Z3181 62),Z6741,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4467 u96 96),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6040,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3424,(R Z6861 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4660 u117 117),Z705,Z705⟩,⟨Z1771,(R Z5571 u93 93),Z1771,Z1771⟩,⟨Z2651,Z6266,Z2651,Z2651⟩,⟨Z3649,Z7087,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),Z4853,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2023 71),(R Z5703 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4374 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1276 121),(R Z5264 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5846,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3209 126),Z6767,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z516 u43 43),Z4510,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5488,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u107 Z2438 107),Z6102,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z6894,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z4695 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1846 108),(R Z5596 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2674,Z6370,Z2674,Z2674⟩,⟨Z3715,(R Z7143 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R Z7676 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4882,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R Z5734 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4415 u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨Z2302,Z5962,Z2302,Z2302⟩,⟨(R u126 Z3293 126),Z6809,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4563,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1700 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z6957 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z4776,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5630 u96 96),Z1893,Z1893⟩,⟨Z2741,(R Z6411 u28 28),Z2741,Z2741⟩,⟨Z3763,(R Z7254 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4044,(R Z7774 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5209 u96 96),Z1114,Z1114⟩,⟨(R (R Z2159 u44 44) u58 58),Z5768,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u121 Z3059 121),Z6715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4442 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1430,(R Z5431 u96 96),Z1430,Z1430⟩,⟨Z2348,Z6000,Z2348,Z2348⟩,⟨Z3339,Z6831,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z606 14),Z4630,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1744,(R Z5540 u93 93),Z1744,Z1744⟩,⟨(R Z2586 u58 58),Z6222,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3596,(R Z7020 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z868 20),(R Z4814 u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1943,Z5655,Z1943,Z1943⟩,⟨Z2825,(R Z6456 u28 28),Z2825,Z2825⟩,⟨Z3818,(R (R Z7360 u28 28) u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7525 u28 28),(R u65 Z21 65)⟩,⟨Z958,Z4838,Z958,Z958⟩,⟨(R u7 Z1995 7),Z5687,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6526 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z259,Z4339,Z259,Z259⟩,⟨Z1182,Z5247,Z1182,Z1182⟩,⟨(R u107 Z2230 107),Z5827,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3195 126),Z6748,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z481,Z4476,Z481,Z481⟩,⟨Z1564,Z5462,Z1564,Z1564⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3430,Z6871,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4670,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1791 u43 43),(R Z5576 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,(R Z6288 u116 116),Z2657,Z2657⟩,⟨Z3668,(R Z7097 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R Z7603 u116 116),(R u1 Z37 1)⟩,⟨(R (R u20 Z994 20) u28 28),Z4858,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5710,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4384 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5271,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2281 108),(R Z5853 u117 117),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3229,Z6772,Z3229,Z3229⟩⟩,⟨⟨Z522,Z4524,Z522,Z522⟩,⟨(R u1 Z1663 1),Z5498,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z6116,Z2443,Z2443⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4704,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u108 Z1853 108),(R Z5602 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u20 Z2681 20),Z6378,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3738,Z7155,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R Z7710 u116 116),(R u65 Z69 65)⟩,⟨Z1079,Z4887,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4420 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨Z2313,Z5976,Z2313,Z2313⟩,⟨Z3318,Z6815,Z3318,Z3318⟩⟩,⟨⟨Z575,Z4570,Z575,Z575⟩,⟨Z1706,(R Z5524 u93 93),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6178,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6964,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),Z4783,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R (R Z5634 u96 96) u117 117),Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z6420,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,Z7265,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4206,(R Z7817 u116 116),(R Z188 u84 84)⟩,⟨Z1123,(R (R Z5222 u93 93) u96 96),Z1123,Z1123⟩,⟨(R u108 Z2164 108),Z5773,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6722,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4448 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5436 u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6008,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3353,(R Z6840 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z638,(R Z4635 u117 117),Z638,Z638⟩,⟨Z1754,(R (R Z5547 u93 93) u117 117),Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z6230,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3613,(R Z7043 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4819 u93 93),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1950 u40 40),(R Z5659 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2842,Z6472,Z2842,Z2842⟩,⟨Z3823,Z7377,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4843,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5692,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2943 57),(R Z6534 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4351,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1206 u56 56),Z5253,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3200 126),Z6755,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4491,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1577,Z5467,Z1577,Z1577⟩,⟨(R Z2426 u43 43),Z6070,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z6885,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4676,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1808 107),(R (R Z5583 u93 93) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2661 u116 116),Z6354,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3677,(R Z7116 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3996 u93 93),(R Z7616 u116 116),(R u1 Z41 1)⟩,⟨Z1038,Z4863,Z1038,Z1038⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5715,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4396 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,Z5291,Z1352,Z1352⟩,⟨(R u108 Z2285 108),(R Z5864 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3233 u64 64),Z6795,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4531,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1674 1),Z5508,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6128,Z2454,Z2454⟩,⟨Z3525,Z6919,Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4715 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5610 u96 96),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2723,(R Z6396 u116 116),Z2723,Z2723⟩,⟨Z3752,(R Z7172 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z88,Z4026,(R (R Z7739 u28 28) u116 116),Z88⟩,⟨(R Z1097 u30 30),Z4892,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5748 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),Z6672,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4429 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z5421 u93 93),Z1381,Z1381⟩,⟨Z2320,Z5984,Z2320,Z2320⟩,⟨Z3323,(R Z6819 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u108 Z582 108),(R Z4576 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1724,(R (R Z5528 u93 93) u117 117),Z1724,Z1724⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3574,Z6984,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z4802,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R (R Z5639 u96 96) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2790 62),Z6428,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,Z7313,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4232,(R Z7832 u116 116),(R Z192 u84 84)⟩,⟨Z1127,(R Z5227 u93 93),Z1127,Z1127⟩,⟨(R u108 Z2177 108),(R Z5779 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3119 u116 116),Z6728,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4455 u96 96) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5441 u96 96),Z1459,Z1459⟩,⟨(R u62 Z2365 62),(R Z6024 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3375,(R (R Z6846 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),Z4647,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,(R Z5561 u93 93),Z1758,Z1758⟩,⟨Z2619,Z6244,Z2619,Z2619⟩,⟨Z3619,Z7055,Z3619,Z3619⟩⟩,⟨⟨Z909,(R Z4824 u93 93),Z909,Z909⟩,⟨(R u104 Z1954 104),Z5665,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2850 u56 56),Z6492,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3833,(R Z7499 u116 116),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35602 ok35602)
