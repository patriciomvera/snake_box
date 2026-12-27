import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31511 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682626059) (lf 972886383511928902) (lf 90117)) (node (lf 7046766629) (lf 116554004594728) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 8265060184905422045248) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 1130534361507938372) (lf 958517) (lf 958517))) (node (node (lf 80999653353768227677749252) (lf 1138746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 94565114232876) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 125351037190230) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1026906483658653724) (lf 1220629) (lf 1220629)) (node (lf 12886466718) (lf 136347495612468) (lf 12886466718) (lf 12886466718)) (node (lf 123709958062288) (lf 137998105485324) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522869) (lf 6051207677487115059220) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 1026906483659030556) (lf 253979) (lf 253979)) (node (lf 15637995717) (lf 1026943867054456886) (lf 15637995717) (lf 15637995717)) (node (lf 61030211084363) (lf 1130512368188047382) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408231) (lf 7305766419586253045782) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138823) (lf 5771788299) (lf 8191246185913173721150) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 1117015860944044072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1035933475868033088) (lf 16040845519) (lf 16040845519)) (node (lf 16645021926) (lf 1130534363252768862) (lf 16645021926) (lf 16645021926))) (node (node (lf 647199) (lf 116554273030155) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 11543593004) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905947) (lf 136347495776342) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765))) (node (node (lf 3691241495) (lf 85767678754844) (lf 3691241495) (lf 3691241495)) (node (lf 1597507) (lf 16643981364) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 1130500272620437512) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 85770363551772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15638143113) (lf 136347495776310) (lf 15638143113) (lf 15638143113)) (node (lf 7315693645) (lf 1130525562596212762) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 8560081973902582349860) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 112159514787894) (lf 8781695128555888640080) (lf 2483134469)) (node (lf 97318390292645) (lf 1008900880973856812) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 8486511192379956658252) (lf 5704933443) (lf 5704933443)) (node (lf 9445854496202495295672) (lf 7969660047360073564168) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 7986470967) (lf 5771837492) (lf 7986470967) (lf 7986470967)) (node (lf 6241820701) (lf 126452293746778) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 6272586616372495335436) (lf 3195163) (lf 3195163))) (node (node (lf 5972860937) (lf 10469425180) (lf 5972860937) (lf 5972860937)) (node (lf 55531042086981) (lf 1026926274868150326) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1130488178260787212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 7969930269934786052116) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 105557411659816) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 112157300195386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 1130512369530224682) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 8781623046772594769956) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1630343) (lf 1105974) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 94565114003500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098997070630109380) (lf 116555346788436) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007277) (lf 7674584199774221926408) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 126452293746699) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 1008918473160097844) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424664121374) (lf 15033417824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 8560081960708442816524) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 918820091930968092) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 116555346772022) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071984270166999238) (lf 134702523645972) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473755) (lf 6494019608349008805910) (lf 3473755) (lf 3473755))) (node (node (lf 94569074278532) (lf 6040272936) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947084) (lf 737338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 138001998348358) (lf 2056437) (lf 2056437)) (node (lf 85770967367708) (lf 7969876242132420296752) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 155659) (lf 9060728872) (lf 936859785516154954) (lf 155659)) (node (lf 26940786647049) (lf 116555346772008) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1008911876090413120) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 105562176667712) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176731410602) (lf 1035922479141044268) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 6510288981) (lf 8456454230) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 7969885227341442498568) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 774704901304713244) (lf 5704687637) (lf 5704687637)) (node (lf 1581121) (lf 737332) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 138000118751274) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 7674521155976508391444) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 1035913683048022044) (lf 2080595991) (lf 2080595991)) (node (lf 14027382921) (lf 1117015860944044086) (lf 14027382921) (lf 14027382921)) (node (lf 61030076801099) (lf 1130525562327777302) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391851) (lf 7969903249436533407766) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 123154362794036) (lf 8191291221909447508030) (lf 1204363)) (node (lf 94569476931722) (lf 15435874344) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513254010252525584) (lf 12885934144) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1693419988264583256) (lf 5682227753418909384712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 116557293273172) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 11543756844) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 136347898544214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 7305577262904345001996) (lf 3326221) (lf 3326221))) (node (node (lf 86871553228934) (lf 1035913683047710748) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570650179) (lf 5771837494) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280644) (lf 1130511267736879112) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 891813891221798932) (lf 3162439) (lf 3162439))) (node (node (lf 6510092317) (lf 94561892663336) (lf 6510092317) (lf 6510092317)) (node (lf 1044953874094915720) (lf 136347898544182) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676909) (lf 1130507971080994852) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 972878685588357156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 9060401206) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 94561892745260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 9150611993433217990732) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 6051207670890045292552) (lf 1007707) (lf 1007707))) (node (node (lf 139277) (lf 737291) (lf 139277) (lf 139277)) (node (lf 16644571321) (lf 7114014772) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 16643981402) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 7969687071156861091852) (lf 3391773) (lf 3391773))) (node (node (lf 50029725442067) (lf 85767947239452) (lf 50029725442067) (lf 50029725442067)) (node (lf 14295802051) (lf 1116998268757737526) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616135) (lf 1130507969470382092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 8781623037976501747732) (lf 3375445) (lf 3375445))) (node (node (lf 1017911383730454691) (lf 136347495333928) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 113263389532298) (lf 116555346772026) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007735) (lf 1130525563669954602) (lf 1007735) (lf 1007735)) (node (lf 3408255) (lf 828759099868315690) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1188972292932182020) (lf 9060728886) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 1026937269984641108) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69826975227999) (lf 8781388844198808289288) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 116554273030196) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212510) (lf 1117018059967381604) (lf 15034212510) (lf 15034212510)) (node (lf 3522861) (lf 909828289194442764) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883331) (lf 123151745466422) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 7305703369191469744150) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 918839882200645672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 123153758814266) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651)) (node (lf 10469212171) (lf 882809992917844030) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548883) (lf 9060139060) (lf 1044949475108126800) (lf 548883)) (node (lf 10920940892388331913224) (lf 704552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027448519) (lf 105561572720704) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 1116998269764829248) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 1008900881645305900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 123153758814294) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 8191327221019652587528) (lf 3326211) (lf 3326211))) (node (node (lf 85771907383428) (lf 774704903586414620) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197744825) (lf 123153758814260) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 138003608412254) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 828747003763834900) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 15638077637) (lf 15301640246) (lf 15638077637) (lf 15638077637)) (node (lf 109412288176133265261609034) (lf 1130496975293464602) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 8781695096670051434518) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 1105972) (lf 8781695121958818873412) (lf 1597587)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 954875278302806092) (lf 15101206733) (lf 15101206733)) (node (lf 136905775456473) (lf 5534689829625983565832) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302667) (lf 123154362794070) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 6040240180) (lf 3691405331) (lf 3691405331)) (node (lf 6510321755) (lf 15033172058) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 188437) (lf 85765799723036) (lf 188437) (lf 188437)) (node (lf 13624729795) (lf 126450682773558) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304034852) (lf 1130522262853320712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293511) (lf 1044936278552674324) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207314882576) (lf 94564040146984) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 50032947060803) (lf 1008911876090232890) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 1130517866685792292) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539321) (lf 7969849213937586257956) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000375941) (lf 9328869430) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1026915279751790636) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1117004865827848268) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 7010438362724686807048) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115755) (lf 105558888153140) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701903) (lf 125359358771296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178789) (lf 7453223273088327909388) (lf 3178789) (lf 3178789))) (node (node (lf 85231410240267290920763402) (lf 85770363158556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295867589) (lf 1035940071326974006) (lf 14295867589) (lf 14295867589)) (node (lf 6913024071) (lf 1130525561656688652) (lf 6913024071) (lf 6913024071)) (node (lf 3539285) (lf 6493992586751244533782) (lf 3539285) (lf 3539285))) (node (node (lf 29140078370853) (lf 116553870131240) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 123151745466426) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007715) (lf 1130511270421233712) (lf 1007715) (lf 1007715)) (node (lf 9060139019) (lf 8560289142783976652842) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 352267) (lf 9328836666) (lf 352267) (lf 352267)) (node (lf 385067) (lf 112161729380396) (lf 385067) (lf 385067)) (node (lf 48934106488855) (lf 125358553464916) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529118) (lf 7969786148149640167432) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 136348502573176) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1117009263874179124) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1117018060370149476) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7453340366678639755276) (lf 3260721) (lf 3260721))) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 1468229559387799623) (lf 136347495612470) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66527500738601) (lf 1130534358286712852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490145) (lf 855785094336987158) (lf 3490145) (lf 3490145))) (node (node (lf 6912663593) (lf 1008911876090232872) (lf 6912663593) (lf 6912663593)) (node (lf 1062963875027697860) (lf 126450951569466) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403)) (node (lf 94567328481320) (lf 1044939579503476798) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1138821) (lf 105562444922932) (lf 1044957171689521246) (lf 1138821)) (node (lf 58827831894059) (lf 8456454184) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1008911878103760960) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 1130531063778312272) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980976582794) (lf 13690830859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 1026915280154820652) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189259) (lf 15435874390) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 85765531271196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151800) (lf 125352782102580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 1130485978969063432) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 7305649324896429572116) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 1035913683316555804) (lf 14966579355) (lf 14966579355)) (node (lf 15637979273) (lf 15435874358) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 1130511268944838682) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 9060728884) (lf 8781650089261079969866) (lf 872488965)) (node (lf 59926672416805) (lf 94561892728876) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322190992) (lf 13690912844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360920) (lf 828743704423596040) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1433735) (lf 126450683002891) (lf 1433735) (lf 1433735)) (node (lf 11363716796102272647188) (lf 7113982004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 15301640282) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 6272568601973985820684) (lf 3277079) (lf 3277079))) (node (node (lf 729111) (lf 85767947206684) (lf 729111) (lf 729111)) (node (lf 15235375299) (lf 8456192054) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 666609718516678668) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260747) (lf 7969885233938512265236) (lf 3260747) (lf 3260747))) (node (node (lf 352291) (lf 11543085096) (lf 352291) (lf 352291)) (node (lf 58829979607107) (lf 12885426234) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 1130534359360454692) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391869) (lf 8191291207615796346916) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221666949) (lf 126452897726518) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 864785690750566444) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400518164) (lf 116554273046612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056381) (lf 7969687068957837836296) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 12885426228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 126458870415456) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 105563585773596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295801989) (lf 112158642372662) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798918) (lf 1130488178797658132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 7969732112650693017622) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 7113981992) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8456421434) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059)) (node (lf 85771235541020) (lf 972878686393663536) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1400971) (lf 126452897726522) (lf 1400971) (lf 1400971)) (node (lf 909359) (lf 116559775957036) (lf 909359) (lf 909359)) (node (lf 1777753) (lf 116556689129556) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 864776894657396764) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608856825886) (lf 125351037157428) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510288977) (lf 16643981418) (lf 6510288977) (lf 6510288977)) (node (lf 3391797) (lf 7969903243938975268876) (lf 3391797) (lf 3391797))) (node (node (lf 103364630364300) (lf 9150539909450900865052) (lf 103364630364300) (lf 103364630364300)) (node (lf 127007486173379) (lf 126450683035702) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257893) (lf 1130500273559961622) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 972878684648833046) (lf 3424613) (lf 3424613))) (node (node (lf 1324114369164197928) (lf 105561572507688) (lf 1324114369164197928) (lf 1324114369164197928)) (node (lf 1695823) (lf 8456585274) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1130534361105285182) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 105562176487464) (lf 972885284000301124) (lf 105562176487464) (lf 105562176487464)))))) (node (node (node (node (node (lf 155653) (lf 1105960) (lf 999907981276201030) (lf 155653)) (node (lf 3288670217) (lf 116554273030184) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 112163071557696) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 9060728890) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 11543429164) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 7114276950) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122323) (lf 1035913683047612444) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935485086) (lf 8456421428) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668568) (lf 137998776573974) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031))) (node (node (lf 253975) (lf 10469687324) (lf 253975) (lf 253975)) (node (lf 13356277897) (lf 1035951066443415606) (lf 13356277897) (lf 13356277897)) (node (lf 61030211084331) (lf 1130514567211335702) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 7969849206241004863510) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 9328836660) (lf 8560181067388035842110) (lf 1204359)) (node (lf 783720904639398026) (lf 125351439925288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8781650092566125297862) (lf 12885770304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 1071984262515638376) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1116987273641803820) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 8456585302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 5838725143) (lf 85767947190300) (lf 5838725143) (lf 5838725143)) (node (lf 4765294659) (lf 1032244) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 134702523547656) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 7969786154746709934100) (lf 3178821) (lf 3178821))) (node (node (lf 237585) (lf 136349911810076) (lf 237585) (lf 237585)) (node (lf 1044953874766020804) (lf 8456585270) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315693613) (lf 1130534358689366042) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 8781442902787499622436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 116557292929078) (lf 8560289168072744091736) (lf 4630618117)) (node (lf 97318390292621) (lf 11543150636) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 8191020976244990836744) (lf 2056315) (lf 2056315))) (node (node (lf 7600842271574581133446) (lf 9060728918) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 6040272948) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 868442) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 828747003226963980) (lf 3244315) (lf 3244315))) (node (node (lf 729097) (lf 85770363125788) (lf 729097) (lf 729097)) (node (lf 11953868503918561476612) (lf 1035933474257109046) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074083391570215076) (lf 1130493675819008012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 8191291198819703324692) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 5771788328) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 13690830906) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040706222) (lf 1130514568553513002) (lf 16040706222) (lf 16040706222)) (node (lf 3539325) (lf 8560289139485441769508) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 442379) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 11543199788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070630109332) (lf 14227783764) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007229) (lf 7969732104954111623176) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 868363) (lf 14026940553) (lf 14026940553)) (node (lf 12684992669) (lf 13690830900) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 1117015861346893920) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 8781442889593360089100) (lf 3244331) (lf 3244331))) (node (node (lf 1946378261) (lf 8265060165114212745244) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182341) (lf 14227767350) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108013067185963206) (lf 101165002874900) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3490139) (lf 8781415873493153955862) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642914) (lf 7114014760) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344827939107644646129676) (lf 8456454202) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 138002266783818) (lf 2007267) (lf 2007267)) (node (lf 85771235803164) (lf 8191246178216592326704) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 286731) (lf 94567328858156) (lf 972888582535184458) (lf 286731)) (node (lf 57727649128485) (lf 14227767336) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 12885606464) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 1130534361642156102) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 105562445103168) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 94565114265644) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1026943867054456918) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 8191246156226359771144) (lf 3285391) (lf 3285391))) (node (node (lf 46732801187861) (lf 7084324429206577840156) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592305) (lf 8456454196) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 138000521404464) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 10469720092) (lf 4228112411) (lf 4228112411)) (node (lf 15638143175) (lf 123153758814262) (lf 15638143175) (lf 15638143175)) (node (lf 61030076801067) (lf 1130531059885998102) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 8191327228716233981974) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 123154631229492) (lf 8191327250706466537534) (lf 1335435)) (node (lf 95668988559498) (lf 126452293746728) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 1116998269160849472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 6493884492663606050824) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302673) (lf 9060434006) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 1116987274044571692) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357895706) (lf 1026943867054456922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 10469408796) (lf 86871553228934) (lf 86871553228934)) (node (lf 6644392003) (lf 6040272950) (lf 6644392003) (lf 6644392003)) (node (lf 107598678076773038304280612) (lf 1130512367248523272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 936849887495585812) (lf 3211591) (lf 3211591))) (node (node (lf 532497) (lf 864785690750451752) (lf 532497) (lf 532497)) (node (lf 1044953874766020744) (lf 954868679756480570) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906480301) (lf 1130511269615927332) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 999900283352629284) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 9328836662) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 864785690750533676) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 126457528238156) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007675) (lf 6272568599774962565128) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 9060728922) (lf 3288473613) (lf 3288473613)) (node (lf 2031801) (lf 475188) (lf 2031801) (lf 2031801)) (node (lf 69825498701915) (lf 1032282) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 8559982881516640485388) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 1026906483658801180) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 105561572507702) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449944167) (lf 1130512367516958732) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 8560289130689348747284) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 3892756520) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 14227767354) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 1130534359763107882) (lf 974947) (lf 974947)) (node (lf 3441023) (lf 8560081977201117233194) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79174032212100) (lf 105557411708939) (lf 79174032212100) (lf 79174032212100)) (node (lf 401455) (lf 105564659515436) (lf 401455) (lf 401455)) (node (lf 48934106587207) (lf 14227816532) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975227967) (lf 7969759126551875895304) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1026937269984591924) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 125352782151780) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 936849886958714892) (lf 3178801) (lf 3178801))) (node (node (lf 51129237069845) (lf 9150503880653881835548) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757849154) (lf 125351037157430) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66527500755045) (lf 1130514567077117972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 7674638250666331865110) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 954868679756480552) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 15301640250) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635)) (node (lf 10470121500) (lf 891817192172601406) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 548899) (lf 3624304651) (lf 999917876880851032) (lf 548899)) (node (lf 1400875) (lf 126450683035688) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 8412724209487914467392) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 1130531063375659082) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 105562176995392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 123156845821996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885013) (lf 125351439925334) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 8781623031379431981064) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 774704903854850076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 125351439925300) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 138004682154094) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7305604288900155785236) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 1117018059967332406) (lf 14027366537) (lf 14027366537)) (node (lf 109412288176133265261609002) (lf 1130500273828397082) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 425995) (lf 8560289158177139441734) (lf 1597603)) (node (lf 24741897609229) (lf 1032232) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 116561923440716) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 5682263782215928414216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433739) (lf 123151745466379) (lf 1433739) (lf 1433739)) (node (lf 12013813906) (lf 123151745204276) (lf 12013813906) (lf 12013813906)) (node (lf 6241869909) (lf 1117015860944044122) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455))) (node (node (lf 1543675913) (lf 864776894657511452) (lf 1543675913) (lf 1543675913)) (node (lf 14161600707) (lf 7114014774) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 1130525561388253192) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 1071957876316946452) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 1008900880973791272) (lf 1335331) (lf 1335331)) (node (lf 58829040083011) (lf 1026926274868150330) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324303) (lf 1130522264732368932) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 8781532974780047196196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 123154362794038) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 94565113970732) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 136353133035596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 7969669054559328321544) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5435957257) (lf 15033171979) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115739) (lf 1008911876090232884) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701855) (lf 9150612004428334268512) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 8560027917512914272268) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 7822284264148849655836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369609413) (lf 112157300195382) (lf 15369609413) (lf 15369609413)) (node (lf 7986864231) (lf 1130534357749841932) (lf 7986864231) (lf 7986864231)) (node (lf 3359063) (lf 828752501456273430) (lf 3359063) (lf 3359063))) (node (node (lf 55528357437477) (lf 6040240168) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140427) (lf 7114244154) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007699) (lf 1130512369932877872) (lf 1007699) (lf 1007699)) (node (lf 85771235426332) (lf 8781695107665167712298) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 614411) (lf 9060433978) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 8191147077034557440008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 116556688949300) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 15435907174) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 7969876222341210996748) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 8412670146501176623132) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 8456421430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 1130488178931875862) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3514795) (lf 891813891356016662) (lf 3514795) (lf 3514795))) (node (node (lf 6912663599) (lf 1026926274868150312) (lf 6912663599) (lf 6912663599)) (node (lf 1062963875027697804) (lf 15435874362) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056371) (lf 1130522266477199422) (lf 2056371) (lf 2056371)) (node (lf 9060122664) (lf 1071961177267748926) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 1204357) (lf 116557292929076) (lf 1071978769453793374) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1026943867054456872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 125357211287616) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1130534362313244752) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046286980775231620) (lf 116557292945492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189211) (lf 1117019159478976598) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 5682263784414951669772) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747780) (lf 864776894657495068) (lf 116558702747780) (lf 116558702747780)) (node (lf 1153027620231151792) (lf 15435874356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1035953273856082082) (lf 1130488177992351752) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 7969732111551181389844) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 126454307012636) (lf 12819095703) (lf 12819095703)) (node (lf 15638143185) (lf 1117019159478976566) (lf 15638143185) (lf 15638143185)) (node (lf 7315742821) (lf 1130512368456482842) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 828759099465662500) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 9328607286) (lf 8781695125257353756746) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728595) (lf 1117004865827684428) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 7010429355525432049672) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695879) (lf 7114244107) (lf 1695879) (lf 1695879)) (node (lf 1387172460461588500) (lf 442420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 1117018059967332442) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 5972877321) (lf 1008892084880850972) (lf 5972877321) (lf 5972877321)) (node (lf 8338874188302428700867) (lf 954868679756480566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 666609718919331852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342667) (lf 8560181044298291658772) (lf 3342667) (lf 3342667))) (node (node (lf 3422904355) (lf 1116987273641295912) (lf 3422904355) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 1116998268757737530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1130500274902138922) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 8560226089090658467876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 9060565046) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 94564040261676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530437) (lf 1008922871206690900) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105589) (lf 6493992579054663139336) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 105561572507700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451359) (lf 1035951068054077536) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 8560054939110678544396) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 864776898818342940) (lf 86871888846986) (lf 86871888846986)) (node (lf 15369543813) (lf 116554273030198) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777095) (lf 1130493676355878932) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 8191093041535610290198) (lf 3359067) (lf 3359067))) (node (node (lf 88253503491431971867082756) (lf 442408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 123151745499194) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1130531061630828592) (lf 679987) (lf 679987)) (node (lf 85771235573788) (lf 999900284157935664) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1663115) (lf 9060565050) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 94564040491052) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 136353669906516) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 891813890416492552) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 96114251522628260181950494) (lf 126450683002932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517712) (lf 1032298) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424565) (lf 8781650055176219508748) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 954848891365916700) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035941177349128326) (lf 7114276918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 134702523662358) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 999900282413105174) (lf 3457381) (lf 3457381))) (node (node (lf 1324114369164197922) (lf 1008918473160097832) (lf 1324114369164197922) (lf 1324114369164197922)) (node (lf 5436465227) (lf 16643981370) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 1130512371275055172) (lf 991349) (lf 991349)) (node (lf 116557292929064) (lf 999906881764573252) (lf 116557292929064) (lf 116557292929064)))))) (node (node (node (node (node (lf 286725) (lf 327691) (lf 1044943977549987910) (lf 286725)) (node (lf 7046832169) (lf 1008922871206674472) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 116561118134336) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 1130517868967493702) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 9329164346) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1116987273641639980) (lf 16040452267) (lf 16040452267)) (node (lf 8120901719) (lf 737366) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 1071957875511640072) (lf 3219847) (lf 3219847))) (node (node (lf 3557007381) (lf 10469310492) (lf 3557007381) (lf 3557007381)) (node (lf 105565935485086) (lf 123151745499188) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668560) (lf 137999045009434) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 828744804740546580) (lf 3408183) (lf 3408183))) (node (node (lf 516127) (lf 1008892084881145884) (lf 516127) (lf 516127)) (node (lf 14564335815) (lf 123152416636982) (lf 14564335815) (lf 14564335815)) (node (lf 59930565173323) (lf 1130517865746268182) (lf 59930565173323) (lf 59930565173323)) (node (lf 3309929) (lf 8191210135125922136086) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 6040223755) (lf 8781541996272953114686) (lf 1335431)) (node (lf 783720904639398026) (lf 15301640232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 105561572851776) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164312) (lf 1130534363923857512) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9961593105864873607178) (lf 1035944471588290644) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105564995944592) (lf 94566456573996) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 16643981398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 5838921751) (lf 1008892084880834588) (lf 5838921751) (lf 5838921751)) (node (lf 5033730115) (lf 105557411708982) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971941) (lf 138001058430984) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195205) (lf 8560081965106489327636) (lf 3195205) (lf 3195205))) (node (node (lf 532509) (lf 10470015004) (lf 532509) (lf 532509)) (node (lf 972891882010476680) (lf 16643981366) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315497005) (lf 1130496975964553252) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 855785095276511268) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 116553870131211) (lf 8781695136252470034526) (lf 2483200005)) (node (lf 130304007577771) (lf 1116987273641361452) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 9150593979034708475980) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 8559955857719852957704) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 7114276875) (lf 1187857) (lf 1187857)) (node (lf 1573049) (lf 125351036928052) (lf 1573049) (lf 1573049)) (node (lf 105180088500219139439820828) (lf 136347495776346) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277083) (lf 7305604284502109274124) (lf 3277083) (lf 3277083))) (node (node (lf 1261056275651919880) (lf 864776894657544220) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11953940561512599404548) (lf 105560230330422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 1130496974353940492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 8191327227616722354196) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1117004865827602490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130517867088445482) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359103) (lf 8781650068370359042084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2751537157) (lf 1138742) (lf 2751537157) (lf 2751537157)) (node (lf 8707709976289488437388) (lf 94566456180780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 116556688965716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 8191093033839028895752) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 9060728938) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 1117004865827602484) (lf 1564735) (lf 1564735)) (node (lf 15034212558) (lf 126459138850916) (lf 15034212558) (lf 15034212558)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867))) (node (node (lf 1946378253) (lf 8412634117704157593628) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172895966150788) (lf 116556688949302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365787996358) (lf 138001058529300) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3539291) (lf 828759098526138390) (lf 3539291) (lf 3539291))) (node (node (lf 1026915284114751620) (lf 475176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114897932) (lf 1026943867054456890) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007251) (lf 138002669437008) (lf 2007251) (lf 2007251)) (node (lf 85771235835932) (lf 8191327243009885143088) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 548875) (lf 11543085067) (lf 972891881070067792) (lf 548875)) (node (lf 57727112224777) (lf 6040502312) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449862223) (lf 1008911876090445888) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1130517869235929162) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 1035933476472012864) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622121) (lf 11543461932) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967257) (lf 15033172054) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028272) (lf 1026943867054456884) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 138001460928574) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 8559964871516177481748) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 85770363420700) (lf 6375596059) (lf 6375596059)) (node (lf 14564253833) (lf 1035953265466703926) (lf 14564253833) (lf 14564253833)) (node (lf 61030076604459) (lf 1130534358420930582) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 8560289131788860375062) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597579) (lf 126452897726516) (lf 8781695118660283990078) (lf 1597579)) (node (lf 1417261) (lf 868392) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 8265096220299510841420) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 141303956300009) (lf 7453115184498247565320) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433745) (lf 6040502283) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 116553870131252) (lf 3959873587) (lf 3959873587)) (node (lf 104576584816600607743361050) (lf 1035951066443415642) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 10134634630) (lf 1116978477548339228) (lf 10134634630) (lf 10134634630)) (node (lf 13356277955) (lf 123151745237046) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 1130514566271811592) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227975) (lf 972878684514615316) (lf 3227975) (lf 3227975))) (node (node (lf 794641) (lf 954857684640038952) (lf 794641) (lf 794641)) (node (lf 1044953874766004360) (lf 105558888153146) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 1044936279626416164) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074084997) (lf 9060433974) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 918828887084285996) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995624981) (lf 1035940072937799756) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007725) (lf 6493929528659879837704) (lf 1007725) (lf 1007725))) (node (node (lf 5435957261) (lf 9329164378) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 8456192052) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701911) (lf 136347898544218) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 8781343810401557757964) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 85769020981276) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 112155958018102) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274567) (lf 1130514566540247052) (lf 7047274567) (lf 7047274567)) (node (lf 3424597) (lf 7969687076654419230742) (lf 3424597) (lf 3424597))) (node (node (lf 29139809902627) (lf 105557411676200) (lf 29139809902627) (lf 29139809902627)) (node (lf 113263322349706) (lf 116556688949306) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 138001058758704) (lf 974931) (lf 974931)) (node (lf 3506559) (lf 972878685991010346) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106507) (lf 105562444922938) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 864785694911365164) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 8412724220483030745172) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826975096895) (lf 828759097586614280) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3422773267) (lf 1106046) (lf 3422773267) (lf 3422773267)) (node (lf 69823350956063) (lf 1035944469373550644) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269275294) (lf 136354743648356) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 999900281742016524) (lf 3211569) (lf 3211569))) (node (node (lf 1946329101) (lf 954848888681562140) (lf 1946329101) (lf 1946329101)) (node (lf 1468229558850871362) (lf 7114244150) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 57731273498665) (lf 1130517865612050452) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375457) (lf 7969786155846221561878) (lf 3375457) (lf 3375457))) (node (node (lf 6912548899) (lf 105558888153128) (lf 6912548899) (lf 6912548899)) (node (lf 114912724033677) (lf 1117018059967332410) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 1130512370872401982) (lf 2023603) (lf 2023603)) (node (lf 85770362912779) (lf 972881985465417790) (lf 85770362912779) (lf 85770362912779))))) (node (node (node (node (lf 9518817198302440800260) (lf 9328574516) (lf 1044953873154637912) (lf 9518817198302440800260)) (node (lf 58826892337187) (lf 7114276904) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 8486511185782886891584) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 7526974222789667537028) (lf 105561572507659) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 9150593961442522431532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 15301640278) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 8560289124092278980616) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747794) (lf 8412490002516081475612) (lf 116558702747794) (lf 116558702747794)) (node (lf 141300197695665) (lf 15301640244) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7969687075554907602964) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 1008892086894460956) (lf 10671579287) (lf 10671579287)) (node (lf 15638143173) (lf 125352782102582) (lf 15638143173) (lf 15638143173)) (node (lf 109412288167125515646877738) (lf 138001058578458) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 936849887898239002) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 1138740) (lf 8781650087062056714310) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 136347898544168) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556881) (lf 112156226535500) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775325369) (lf 6051198663690790535176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 123154631229526) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703204) (lf 125351036895284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 123153758814298) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 5972877333) (lf 918820090991263772) (lf 5972877333) (lf 5972877333)) (node (lf 15235342531) (lf 475190) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132933) (lf 1130531058946473992) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195211) (lf 7969849205141493235732) (lf 3195211) (lf 3195211))) (node (node (lf 303139) (lf 1035922479140667432) (lf 303139) (lf 303139)) (node (lf 58829979623499) (lf 1035933474257109050) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 1130525563267301412) (lf 69826438324271) (lf 69826438324271)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 123154631229494) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 11543167020) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 13691240524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105595) (lf 8191029983444245594120) (lf 2105595) (lf 2105595))) (node (node (lf 401425) (lf 15301927012) (lf 401425) (lf 401425)) (node (lf 34638576050203) (lf 1026926274868150324) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1026943868799320160) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 8781388846397831544844) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897477251082) (lf 864776896402423836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13758931077) (lf 13690830902) (lf 13758931077) (lf 13758931077)) (node (lf 7449927751) (lf 675621316220600340) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 7453223278585886048278) (lf 3408215) (lf 3408215))) (node (node (lf 29139809902597) (lf 125351036895272) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921869) (lf 704570) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 1130514568956166192) (lf 1007667) (lf 1007667)) (node (lf 85770967089180) (lf 855785096081817648) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1155211) (lf 9328869434) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 126458065109076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 8560081958509419560968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705567) (lf 6040502324) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338137) (lf 136354877866086) (lf 6510338137) (lf 6510338137)) (node (lf 3326257) (lf 8781532961585907662860) (lf 3326257) (lf 3326257))) (node (node (lf 86321998758028) (lf 8486457122796149047324) (lf 86321998758028) (lf 86321998758028)) (node (lf 15503777987) (lf 123151745499190) (lf 15503777987) (lf 15503777987)) (node (lf 1621361843598311464) (lf 1130493676490096662) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3375461) (lf 909828289865531414) (lf 3375461) (lf 3375461))) (node (node (lf 1324087980348211234) (lf 105560230330408) (lf 1324087980348211234) (lf 1324087980348211234)) (node (lf 1062962225558880396) (lf 126452293746746) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795)) (node (lf 9328558120) (lf 909834889216999492) (lf 9328558120) (lf 9328558120))))) (node (node (node (node (lf 1335429) (lf 116557561364532) (lf 1071984267011932264) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1035951066443415592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1026926276613275712) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 1130525566756962392) (lf 7986667575) (lf 7986667575))) (node (node (lf 253969) (lf 116554004594699) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 9150611975841031946284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398212635) (lf 126452293746774) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 918820090991247388) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119024) (lf 868404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1130493675550572552) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8191093040436098662420) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 1035913684658733084) (lf 14966579351) (lf 14966579351)) (node (lf 14564335753) (lf 126452293746742) (lf 14564335753) (lf 14564335753)) (node (lf 7315742797) (lf 1130514567479771162) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 7305703376888051138596) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 105562176487478) (lf 8560262142076933308496) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 954857684640104492) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5839167571) (lf 1026932871938129996) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 7305577260705321746440) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 1106006) (lf 1433759) (lf 1433759)) (node (lf 4228309043) (lf 8456159284) (lf 4228309043) (lf 4228309043)) (node (lf 6510321693) (lf 126450951569498) (lf 6510321693) (lf 6510321693)) (node (lf 3522841) (lf 8781325796003048243212) (lf 3522841) (lf 3522841))) (node (node (lf 172041) (lf 1035913683047727132) (lf 172041) (lf 172041)) (node (lf 1613893) (lf 105559156588598) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1130484879725854732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457357) (lf 7674755343157132083220) (lf 3457357) (lf 3457357))) (node (node (lf 6644129827) (lf 94566456066088) (lf 6644129827) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 105561572507706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 138001058709546) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 8781587017975575740452) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122439) (lf 7113981963) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1026915279751823404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530389) (lf 1026937269984608340) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 828752500516749320) (lf 2105581) (lf 2105581))) (node (node (lf 11879456909) (lf 15436177510) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 954875276826345524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364418591) (lf 15033253984) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326247) (lf 828759097855049740) (lf 3326247) (lf 3326247))) (node (node (lf 85772310036618) (lf 7822338307344378200092) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377247941) (lf 1026937269984591926) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1130496974890811412) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 8560027923010472411158) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 8456159272) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458639373) (lf 126450683035706) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395718072385586) (lf 1130534360165761072) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954848891969896476) (lf 1044936280431722544) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1155085) (lf 9329000506) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1008900880974135340) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 14228111444) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303889002688) (lf 936849886690279432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161207443) (lf 954848888546983964) (lf 14161207443) (lf 14161207443)) (node (lf 105565935485086) (lf 7114244148) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179345) (lf 136347898544234) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 8781695091172493295628) (lf 3473717) (lf 3473717))) (node (node (lf 103364630315148) (lf 85767947468828) (lf 103364630315148) (lf 103364630315148)) (node (lf 14027382981) (lf 737334) (lf 14027382981) (lf 14027382981)) (node (lf 16712016101) (lf 138001058545686) (lf 16712016101) (lf 16712016101)) (node (lf 3506533) (lf 1044936278686892054) (lf 3506533) (lf 3506533))) (node (node (lf 3288670245) (lf 112157300195368) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1032250) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1130517868833275972) (lf 958565) (lf 958565)) (node (lf 9060401192) (lf 1044942878038360132) (lf 9060401192) (lf 9060401192)))))) (node (node (node (node (node (lf 548869) (lf 1138728) (lf 1071965575314260038) (lf 548869)) (node (lf 7046766601) (lf 1026937269984591912) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 954868682575216704) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017453136398098442) (lf 954868683447631936) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 94566456410156) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 136347495645270) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7969849198544423469064) (lf 3227907) (lf 3227907))) (node (node (lf 5704491029) (lf 1116978477548240924) (lf 5704491029) (lf 5704491029)) (node (lf 12819218590) (lf 7114276916) (lf 12819218590) (lf 12819218590)) (node (lf 140752589619408) (lf 137999716098084) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567))) (node (node (lf 778271) (lf 1026906483659063324) (lf 778271) (lf 778271)) (node (lf 15638077639) (lf 15033172022) (lf 15638077639) (lf 15638077639)) (node (lf 59930564976683) (lf 1130522263792844822) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359083) (lf 8191246163922941165590) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 9328869428) (lf 7969930293024530235454) (lf 1597575)) (node (lf 95669055742090) (lf 1117018059967332392) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502292496) (lf 136352327729216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 5460866824533992112136) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 1032278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044239291965458) (lf 1026906483658752028) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 5033746499) (lf 112155286782006) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1130507969201946632) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973))) (node (node (lf 794653) (lf 94561624227880) (lf 794653) (lf 794653)) (node (lf 1044949476048404616) (lf 1032246) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906676941) (lf 1130500274499485732) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 891813892295540772) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 116557561364534) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 94566456131628) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 125358016593996) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 5682272789415183171592) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 9329000538) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 126450682773556) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 8456585306) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7453178237092054122508) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 918820090991296540) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 12885426230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1130500272888872972) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8560262109091584475156) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 426024) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 112158642372666) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130522265135022122) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2751602697) (lf 136348502523958) (lf 2751602697) (lf 2751602697)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1008922871206723668) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058959936815292) (lf 8560027915313891016712) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 116554004594740) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 15301689444) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457325) (lf 882806691430170636) (lf 3457325) (lf 3457325))) (node (node (lf 6241361947) (lf 918820093004709916) (lf 6241361947) (lf 6241361947)) (node (lf 1630279) (lf 6040502326) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1130507970007253012) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 7231916392896497319958) (lf 3178845) (lf 3178845))) (node (node (lf 125355399856260) (lf 8456192040) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 15033172026) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 138003608961118) (lf 2056439) (lf 2056439)) (node (lf 1035913685531148316) (lf 8781695110963702595632) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 999913478834339920) (lf 286739)) (node (lf 57727649128457) (lf 123151745466408) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 12885639232) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1130522267282505802) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 12885426187) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 8412724198492798189612) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 1117015860944044118) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 7822194192156302082076) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 15033172020) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 138002266234954) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 6051225691885624573972) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 8412724189696705167388) (lf 4228112407) (lf 4228112407)) (node (lf 15637995657) (lf 125351439925302) (lf 15637995657) (lf 15637995657)) (node (lf 58830516477995) (lf 1130493676758532122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162479) (lf 8781650060673777647638) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 126453166161972) (lf 8191291225207982391364) (lf 1335443)) (node (lf 26941055131685) (lf 8456585256) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 8412670172889455689804) (lf 15101206735) (lf 15101206735)) (node (lf 141303956299993) (lf 8559919828922833928200) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1695889) (lf 9328869462) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 5771804724) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825607806998102042) (lf 123152416637018) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303))) (node (node (lf 10604437638) (lf 85770363109404) (lf 10604437638) (lf 10604437638)) (node (lf 13624713411) (lf 125351036928054) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1130517864806744072) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 999900282278887444) (lf 3260743) (lf 3260743))) (node (node (lf 794689) (lf 94563771711528) (lf 794689) (lf 794689)) (node (lf 1663051) (lf 105559156588602) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130514568150859812) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506553) (lf 1071957877390688292) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221568645) (lf 6040240139) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 94564040228908) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076869) (lf 13691076684) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007709) (lf 828744803935240200) (lf 1007709) (lf 1007709))) (node (node (lf 139273) (lf 1035951068658057312) (lf 139273) (lf 139273)) (node (lf 16644571321) (lf 918839882200645684) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001951) (lf 8486529217773582450784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 828752500785184780) (lf 3277089) (lf 3277089))) (node (node (lf 50031738707987) (lf 10469457948) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 1008918473160097846) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927779) (lf 1130517865075179532) (lf 7449927779) (lf 7449927779)) (node (lf 3490133) (lf 6272631657866327261206) (lf 3490133) (lf 3490133))) (node (node (lf 55528088969251) (lf 112155286749224) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679437) (lf 6040502330) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1130507971886301232) (lf 974899) (lf 974899)) (node (lf 3539327) (lf 7969903260431649685546) (lf 3539327) (lf 3539327)))) (node (node (node (lf 221195) (lf 116557561364538) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 918828888023990316) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 123159530176596) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7305703361494888349704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570256915) (lf 1032203) (lf 5570256915) (lf 5570256915)) (node (lf 34638576148527) (lf 14227767348) (lf 34638576148527) (lf 34638576148527)) (node (lf 14966964382) (lf 15301853284) (lf 14966964382) (lf 14966964382)) (node (lf 3244337) (lf 1044936278015803404) (lf 3244337) (lf 3244337))) (node (node (lf 10478164980977407000588) (lf 954848888949997596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1468229559387742274) (lf 704566) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 66527500754985) (lf 1130525562193559572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 8191147084731138834454) (lf 3440993) (lf 3440993))) (node (node (lf 6912598057) (lf 105559156588584) (lf 6912598057) (lf 6912598057)) (node (lf 130306155323533) (lf 125352782102586) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419)) (node (lf 94560953106443) (lf 999903583229689918) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 1106053) (lf 105562176487476) (lf 1071975470918910040) (lf 1106053)) (node (lf 58827831877675) (lf 737320) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 123158187999296) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 1130525566220091472) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 112159514902604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 1008900882987483180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007636) (lf 126450951569494) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 8781695088973470040072) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 94568469331996) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118384) (lf 1117018059967332404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007363) (lf 1130484879457419272) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 828752501322055700) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 125354795368476) (lf 12819095707) (lf 12819095707)) (node (lf 14564237449) (lf 126450951569462) (lf 14564237449) (lf 14564237449)) (node (lf 109412288176132714901618730) (lf 1130507970409906202) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 828755800930730020) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 136348502523956) (lf 8560289160376162697290) (lf 1089541)) (node (lf 26941055082509) (lf 94561624293420) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 1008918473160179788) (lf 15101206673) (lf 15101206673)) (node (lf 136904835801273) (lf 6493920521460625080328) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 126452897726550) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703188) (lf 126450682740788) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 125351439925338) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 6051207673089068548108) (lf 3227927) (lf 3227927))) (node (node (lf 188425) (lf 954848888547098652) (lf 188425) (lf 188425)) (node (lf 14161633475) (lf 136347495383094) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1130534357481406472) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244363) (lf 7969876226739257507860) (lf 3244363) (lf 3244363))) (node (node (lf 2885984291) (lf 94565113888808) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 105560230330426) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 1071946879120293924) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 8781541981979301953572) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074183301) (lf 125353386082358) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 94566456148012) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726246480931749908) (lf 1117004866230616140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056429) (lf 8559964864919107715080) (lf 2056429) (lf 2056429))) (node (node (lf 663569) (lf 15301640203) (lf 663569) (lf 663569)) (node (lf 32439015923739) (lf 105560230330420) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 1035951066711900256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 864776897476165660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674949) (lf 1117004865827602486) (lf 15369674949) (lf 15369674949)) (node (lf 7986798663) (lf 1130485979774369812) (lf 7986798663) (lf 7986798663)) (node (lf 3424599) (lf 7674584207470803320854) (lf 3424599) (lf 3424599))) (node (node (lf 55528894308389) (lf 126450682740776) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688581) (lf 136347495612474) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 1130517867491098672) (lf 811091) (lf 811091)) (node (lf 85771235524636) (lf 891813893100847152) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1269899) (lf 123154631229498) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 954857686116761644) (lf 516143) (lf 516143)) (node (lf 103367511432038939215052822) (lf 14227947604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249018081) (lf 8781442887394336833544) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 85765531172892) (lf 14161191059) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 123151745466420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338129) (lf 15436071014) (lf 6510338129) (lf 6510338129)) (node (lf 3375413) (lf 8781541968785162420236) (lf 3375413) (lf 3375413))) (node (node (lf 103364630364308) (lf 116558702215196) (lf 103364630364308) (lf 103364630364308)) (node (lf 15503843527) (lf 125351037190198) (lf 15503843527) (lf 15503843527)) (node (lf 136904835916005) (lf 1130496975025029142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 936849887629803542) (lf 3391845) (lf 3391845))) (node (node (lf 1324114368627277858) (lf 12885426216) (lf 1324114368627277858) (lf 1324114368627277858)) (node (lf 1062963875027648652) (lf 868410) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1728691) (lf 1130531062570352702) (lf 1728691) (lf 1728691)) (node (lf 9060139048) (lf 936856486981271620) (lf 9060139048) (lf 9060139048))))) (node (node (node (node (lf 1597573) (lf 9060401204) (lf 7969885257028256448574) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 15033172008) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 126456722931776) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 1071978764957499486) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 116557561380948) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 126455380754476) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 868438) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913))) (node (node (lf 5838659603) (lf 954848888547082268) (lf 5838659603) (lf 5838659603)) (node (lf 1153027620096901296) (lf 8456585268) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731139264581) (lf 1130496974085505032) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522881) (lf 8560027921910960783380) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 10469851164) (lf 14966841503) (lf 14966841503)) (node (lf 15638077577) (lf 868406) (lf 15638077577) (lf 15638077577)) (node (lf 7315742765) (lf 1130517866014703642) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 7969786163542802956324) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 105557411676171) (lf 8560289163674697580624) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 94563771777068) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 13690945612) (lf 6107603027) (lf 6107603027)) (node (lf 9187586568371679461560) (lf 7674512142180183867400) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695903) (lf 1138774) (lf 1695903) (lf 1695903)) (node (lf 4228309015) (lf 105557411708980) (lf 4228309015) (lf 4228309015)) (node (lf 6241820749) (lf 15435874394) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 6051225687487578062860) (lf 3162395) (lf 3162395))) (node (node (lf 729109) (lf 85769020948508) (lf 729109) (lf 729109)) (node (lf 55530505150531) (lf 1008911876090232886) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 1130485979237498892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490125) (lf 7969903248337021779988) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 3624304680) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1035940071326974010) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902830) (lf 1130507971483648042) (lf 16040902830) (lf 16040902830)) (node (lf 3473789) (lf 8191327236412815376420) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1237127) (lf 9329000502) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1035922479140782124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117112149942421) (lf 1035944469373567060) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 7305649318299359805448) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 126452897923174) (lf 14026940557) (lf 14026940557)) (node (lf 12953559213) (lf 112155958018100) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 136354475212896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7453277316283856453644) (lf 3457321) (lf 3457321))) (node (node (lf 86871821664394) (lf 918820091662532636) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 1035944469373550646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365787996386) (lf 1130500273425743892) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3440987) (lf 8781388851895389683734) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 105557411708968) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551661581) (lf 7114276922) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669)) (node (lf 954848892238331932) (lf 1071957878195994672) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 42334217805837) (lf 475147) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1026915279752052780) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 123151745499222) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 972878683709308936) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1008892084880736284) (lf 14161240211) (lf 14161240211)) (node (lf 12886466734) (lf 704564) (lf 12886466734) (lf 12886466734)) (node (lf 1153045214564909264) (lf 16644030584) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506485) (lf 5682272796012252938260) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 1008892084881113116) (lf 1302559) (lf 1302559)) (node (lf 14564253893) (lf 8456454198) (lf 14564253893) (lf 14564253893)) (node (lf 136355080093924) (lf 1130507970141470742) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 1071957876451164182) (lf 3539301) (lf 3539301))) (node (node (lf 2751766537) (lf 13690830888) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 136347898544186) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 1130525565414785092) (lf 958549) (lf 958549)) (node (lf 123154362794024) (lf 1071964475802632260) (lf 123154362794024) (lf 123154362794024)))))))
set_option maxRecDepth 524288 in
private def p31511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc60f46b78d6e1e8c35746f384de436c14ac0a50d660a5434786f2a1fb001c1b650fb8b1a360a87ac06f00e2364286dc0d901a234ba4decd91031235da4dbc1d7148526d64db89bd0b5e26d236cc30f05fd086636c8db921ea432c10c81ff21f5086686d8218a0f30a0c1834219843241e46ee50fb9a6e01248395079a0f20bfa10cc6d921ea01d410c822d0cb2195c145825d050608ac0178a871b4601bc87d80d5101543ee14190f500ea08ac01290cb07f2434c061819f1c41202e13590f88db343d48658219045a091c12880531b9637740388269101602dc0bf819f1c42434c06a86d921f3435c87bc30905fd1b6610186d887db0fb436950e3a19641ca405d0e30172202c87b8d369017438c05c880aa1ef43d402990cb00d5438e87a80532196438c8398d36a1eb43d405890f6a1eb086487986590cae43d413190f70336363409b813121f143de10c90f304fe43da87ccd711a6e015c84750f7a0f20c0a87acd53043243cc06490db04fe01b41168241045636e4017803300822a1c6d1816501021a8434086bf21ea0c0c05f819f03360f347108d8d1c2a03ac2518152a1eb086483c90f38cb2195c130826500f20a0c87750f184ca43be0df822aa1db0f3c84583eb07d2382c7008e1b0646439c71090eb883213ba874c7b30e51439e1fe818d014a1aac35786810d121d04396842709920daa6f4c7b50d59086610c8de88e73029439c86cca1cb01dc0ad50d5a1aa059403a8d52a1c3196432a82ff14f70c1c13f831e8433086402e80b921c9086653d82191bba0c3c18180ab053908660f58dcb043208bc6dc82311aa629ec87090e59a6e438e183819b026e3632870c053219b036c0354a87832e42fa53dc21903d6372c05680bd04fe377411782311b72354c02986d9101704f409b8d711b1a1fc607881288db301ac69b46b98d721e4c36c43ed8f661a7210cc3ed04320c1a1f6c3ed0fe22a1a10cc219219a09fc6ee81fd03c636e21f6c80b21b607ac6e580ab033e066c0cb8e211b1a368c07583ed1c2a422c705847314f52a1e0cf819b032e38846c68da3094638548458a871c1541e61878de8950f11cc54341eb80f207aa4d8c3e9079126be03d907892231a3c36d47f18cb2195405580b1017e067c0cb8e211b46135c26584a321aa38541e4891114fa05e41f48504843326f44d88219033e26bc710421984320bfa3f7c04900d51a2e3e484358f761e2210ccde9061226dc4d487f103d6372c10c87ef1362436c1878ddd0d8a035470d90d707f2434c1db868b1c42385427584350791437e13f80dd0541437636d80a50d1e1aca0f5c283044d078e0f1801d03d5436e0bf81810306368c6c680f980ee03e286cc1b903e9433686790cc81f303e40af50d78522296e05286eb0e731ecc35546c581b20a4437586810d5602941fd83fd21a11a2e06a82910dd61bc4340868b0d561b3c05290d31c4213ac27881b102c243540ad8da287db368c86a90d300de19642518a8b14b60864489815302f205dc36086c500a2025c342868b079e1ab439c83bb014a0c9406b8e0107da386a86ac16102c605946b88d5300a2024a869c409080a4346705908b1c29433e05b80b9060d433686590cf04fe37744dc8203219a34da867d0cb05fe0c1c0cf8e21219a34dc8678de9061e080c6ee50cf937a26c44d7c4d7135d4336864806aa19702ac0568306a193195c2f785e1009a013c2a150c7a0ae1892862c01f0066078234dc7c50d36430e3db8652a18317c42f0835708c142fe03b815ea0b3107427743018c16416217fc301017a0bfa384c60706a2118234cc6990e1142f616d870b0d361bdc3d282b50402189a852d0a50e1542ee30184930af618e2314c4550e9e18a434bc6970f5d42e63038666a16f02241fb50b58c1642a284ed09d0e151c763d386f98f761be234ac7a90d2a1c7418650b38d021d0421450b1818213b2857d07b00691c6634d8718a15b185c33a50ab8e321c0e3e38702a153191433a50a78f8a42963e386f6a0fb0adc37dc65320fa1bea851c5fb0c51428609282c28f3f1e7c2ee474d8f561d3284fc7490eb71f1c3ad509d8f8e1e92383c6950e0e0b0a84dc7490ea71f1c3a950998f561bea84bc61d0906425609284748bc717bc2f1906484470a0c11150938b4e0d741f850918c4a1dbe27d87a90f561dba7f0c60508c13bce77982371fc1423e02e908d81c201aa1e2c3310789422e03d841706620f32844cc4718a615ac62546418cee1902843c111005e079a842c2930da61ecc3755083815602bc273508185be199a397c72f0f261ae283fc0b5017600d23bcc6530ef241f63d587bca0f707040e185f8a0f310641e6507780c218e430f837aa0eb187c31f507380ba01aa838c4950c8141be3018640a0db0a042e243c580f6105c1e2506b8caa141a834cd2d094634ca274c07b065e41a2272c4e9017e1392834c3e7081e0f12833c2e30ccd41961708666a0c712d432483b50b3a129c329875b20c31f1c3db505f8bf6189c295905d8f4e1dde3dd87768bcb17c42f285ab0ccd416e32484b5076a12b282cc6270ce6415e3d290558f8e1f12829c5fb0c1e12143145051a0a231bc23e8c8ca0a312042438c62a09f17ec3088628a09b11142238034a097167c51650498c960ab417382d8a08f12c432484c90886129a312c5fb0c49) (ReplayFast.packedGroup 6 0x325a649ccb709ae324a583c5770a7d2bf663c864315fa42b46e687c895fb2c1c26b8afc9627185c51686430bf633f458986270f4e37363dd870d22f52c4e2f085ef0cae15a42b8853f162533f62fd82ad217931e61568a2d0c8631e467e85fb0c2242f458f4121a2fe0c3c0cb8a8721960c1c00d828700d6373409081370d0234826e6d199027a346263cc2ad163e1804516864305b61c2c3e386f718f2377c6ca8197060e09fc58f8dcd03fa0ad263cc5e10bde195c2f88b1f056a0adc0e581d7020204246758c790a7e18dc231471986120bfc5cf8cfb0c860ab416d870b0f8e1bdc6868a2d0e3207f415a8b1c994333f466284d71941467e26b8b6c8f531eac3d4519d8d6602928cdcd9722fe35fa8ccd199033645fc09480f11ab146666b9911b1aad465e6be917f1b291d663ac87730f991d2e3dd874aa32b180415482b6a32308ac6df4c25861230948c88bf8a3272edc612d19305ce0bc4612519397460ba45a24719a2f60c3438c870aa3230bac599518f84421b8c3d186d7231b44748c5c5470b79462630a84cd0ce9461e15482b4a30b37bc2038df8a30701dc1148227005e02f485f5181836608a28bfc19501f145f603b80f302e205728bdc2ad05e20b6a8bcc28722ef10542e151758f8e1f1485a51739b2216346ce5069a0d2346a26dc14d09b636828b8c415018545be1938014a2cf43dc183515b89ae36228a7c197060d452e14385c2a23703cc5434d3da23634f40b18d40a23705b40b28d589de71804779510d80be066c09450f7817e170a835c1831b05386602e817f21c6006c0948e189de70aa48524e19830606046b94db382fe06040c18d9101f235da4dac567211644f2405c28b0d011a1610e80a51bd21b82340c21904de17bc2f380d50d0a202c8358073014a1aac34086a10dd61d046d985671c3200dc024804d009e43cc0f58ef3136a07f46a18dab07b20212779d15b2296351270cd0e30d0936ce02e80d5043209bc32b85ef0bce17846d9806b015602b406d838f07060c0c879855f0a7a0c240f5910d052e078c8ad81fd1a8536ce10c8659003601240258a8702fa36cc2f785e7071e0e242af8d9f1c32152c89a4db3809243cc027804d01aa08642f785e7071e0e3421684290abe13e41e8910d1de636ca835c6850432456487b868f084a422c2f785e7071e0e342af8e1320d6383c102854b09f2287287bc05d0432195c2f785e70ace43dc88d914f00f60f341e4801f065e43341fb514f9b06452451482050272384c1d08e0ea237017432b80af016a01ac00f8049009a013c87983f70796453c88650f78bce17bc2b3805d0432038c0358019003e012402690f3221a453c20783cc90170fe42008407081a102c3478e070de7067c277468fa1160e247064685843245648b38685080e102c8aa4685843245648b380d504de202c68f8071014a454c35686b30d0a1a3c37087950de609bc87b911b1a5a16342db916983e22e7a88dc5ef0bce0ebc84591550ace155488d50f7837201c42f785e7043a1634696908b0ace4432379c1b900e209bc11690f3043a163469689b121ee1bca405c0790506089c115822d21e6091c017915d150e202c0378d1aa2cf0354101916700f20a0c113822b21e600940178033150e45a48b2806f026e35ca8b4c3f90802101c20683cd1c1a384406f819f0185459e8b49167080e102c8b681371b0545b684581371b0145ae6e1908b1b8145a603881371aed459e10180d522a709bc05286ab0d021bac8a9516580f20a0c113822d1015458e1e483e9079e00e40415161837215540fd515f8f461b5a8a7d14f1b5d45760fe82031a39456e11b82311b4945660cd91568d3f1e8c34f515780be04ba8aacd2d211634aa8a9c2ff06120a5a35bc0a50d6e049a852c2b5214a0b6a8a8c7c70e1538262a585551c11453e116822f03d6370a86dc0d10196436c4d88d1487d301ec84583c91a960fa4702514d8c020ad438e86268ddb1a8c3768292a29708bc6a151498aaa380a8a3c7b50d45296e52d8292a28b36742aa908b1b3541862ee865320c21e6a34dc69b0ce9450e2fd869b216945060298092a1f301cc8a0819b20b237240c690f9033641646e484a3031a01cc34480a5228303640688dc50712347a344c22d00e61ab435786850d121b0439a86d703ee003c00990cb060e054c1dd80b302c20f3c03f80991a8944fe3da86e0a237446c679513d9a5a44740689084a27706040b280a5010644e635587b30d4144de03a8049012544d665f8bf30296266a0bdc6590092012c0bd4729807243f403481f70d3a004c340872906d926c620789b0a267101c2058e028d271ccc05286930d6943f636986db0d021a3c34e873121f944c635780a4a25f436c13790f51b22370468f840b197e2fcc0a6912d814a1aac35786810d121a7439690fda1fa01a2895c0a522530db435791278f461cb2892c247044d448e36d876b0e6144861378cf317e6085c14986eb0d021b4c88e511f836608aa88ec1b903ed26c603a89b0a237085c5f95119864e11cc1b951178aaa0db288ac02f0455444e141822aa223101c205910f9baa422c6e9510d953e2a842d78aa8a217422c70351099b36422c6ce510781b2100414a46f38de61004697510580d6012c0268d5a8ddb1ed43765103809601aa880c07b081e030a87fcc291846)) (q (ReplayFast.packedGroup 6 0x30441788bae975b135c5d651a985aa0bda8d3c0bf234b02f42e15191817a02c40d981b92321468601c91a0a347151c2e351a182ca02028cfcdcb179236e2459c65500e201b40398d451b8645ac4d884730a0a371427b88b2a33309cc1348dcea32f1634708510584f6372a881c0cf014921ae1858296907f13dc21643b3828e04840cc819722fe05fc05f80bd016221ac09b8d7f1b12033c13b90e1107e440c88280a51a7e1aac35686af00721ecc3da87a30d421a0c36b8ac903fe35d45e48d7703720ecc0fd815d0a8e05842e380811b1a085c3378b38959302f405890d903ea447c6bb483fa2fe065c09b8d7f04ee033c43581470242196432a831b1af2080c185883f1591456e20690d2a2832dfc1748b2a90d704dc0a38121032e45fc32c86551afe033c13b914106364324101830b159221ac1788894959345fc0cb8d7f061606646c490e102fe02f486b822d230635dc10b8ac9177945068bf81991b1243840cb8d7f04ee033c0a3812102fe02fc05e80b12206029435587b30d42441469f8039027a355c079815d02c2020c04083cf045a0f248c18d831aee16344a643b3a2fe02fc058803101ce03cc1e680151aae360c1d9816d010544168bf917d027a355a881c07100da35dc877cdcd1a7d438620284091b06422c6c050cf880a0292864cdcf057e35e285ec27f229d35f663c8d7ca14b30945db4de9802a02946f486828dcb1dac3724d7d827a04dc6b286811af9369e6d38dbb00f243ba70cce191b452f260df8bc8a11b1d042164ef380be06740954e1985aa372a363c18b00de1b1a393c7a30e4d37ce0df8260825b017c09647338e2e1cca6efc30f0545373603a8243044d361e14085c28d8f0bdc0a887150ed61b1a6acd139014933f63da8cb78d5a0292651cdbb05aa373a5e4c079048208a25d0cbc9174131e631182ca96c312c422184c909511a3605e868c968b01c410d4ad797a6029255cc5fb15ad268685f80f302f921ee03b86590036015c029887a91cb0a3c611485d84fa08aa354c7bb0e191a3605582a28ceb0174025908c85df1d1c38b86a883ab1b943b586a6839b0374128829c82b701d406e82512281048632c81210cea0bbc0ad8d5902ee073417889a1020a2c7a0e6c6550cb20484612919305ca0c6c0ad82ef02ee24fc69e80dd1ab219d451688e5027a346a0adc6550cb20484612919305ca0c6c1778675145a01dc5b081cd03aa06640ad817d01ba1a3447281371a2d1a3651681210cea0bbc09881cc89ab13c427241d5945a048433a82ef039a2d840ea81311add07565bd8ba309ae13520e6cb6117460bcc5bd917f184a464c17281cd03aa06646c4866f09962d146c641d58caa1964612919305ca31e418d41cd96f621745d1917f00ee195432c8c2523260b9418d8d75157207340ea81d114a60a64564815b217e05f4048803101ce090c5a983cb1aee360c10e83b10dca00543b5868c959345fc5644ca19b1219bc6c64c978c4e2e3e32987a70f761ee25b0c2f119f51b7e3cc86de91cb23942f085f100d6013402790c908ce2e3c55c8b6103ae04246ad4c938036012443dc17d02b90bbe090867510f601dc8bf917d01e6057485f816102fe066438c82ef026e0afc6998c2523260b945d18b7b0cde132c69b8b45968a2e12177cd3f1b1201b406482ef09ab2db41788ca285df30941778ba309ae2dea177c2ef05e2331c26484d50e731ce40d84bd38f261ac25e4c139028634625d0cd87026e34c2472c8e505e2216a43dc121184a464c17286590caa1a046b981371a360174025806b01c20c6a38cc0ab016e440a340c05f01e204b233ac6750e3235cc3408da1033a21ec097468197be1a045fc4b458cb2195418d850516270a048bb4719a2fe19d45fc81210e3203cc85f80bd159302fc0cc8d890cde25362e18d8c8e3319d48bf85e10be21c64231894d0596465a4a6cbdf17f212445e984e522b51c665e4917f0cea355c0848ac88c5317ec21f848b096618a234bc6970e9d19d6599812517a5048633a81212336365c38c81311acd1c665ef8bf901e642fc0cc86811be91c2e0fe8da88243324c33a8b3315920bfc516887b0e16048432c8d5902ee04144a6470ba236365436c8d930e1607f46c7470ba2361b646c990cb00ae080c0358d1a8d03135c5e946758c8619d434081cb1de62ae2340c70b0e3219d45898681032e0c1c1418b45061e28b432c86430cae097455c8a530c020aa40e890a48d032d141878a2d17420a1c3404ba196f62e8c183819f233e3682589cc930e17377c33a8ab91a1a466c33a8ba3145a17842f786430cae0aa416d870b0f8e1bdc3d282b5056e072c0eb8b8f0a7e15a456b8ba10c6e04d46f94ad78c16189a33ac7190c860ab433a81cb16260bfc68690a515ad2c4e5898ddf192743840cb8d94962728b458990cf061e324c183828702421a066c982031a3638643404c939626433c86586750396065c0cd8d73026204dc8828d1a962719d48cd8d971626373c6498c7980ee057c63c815a9927072c05b80ab026204dc8828d2698f31964017801b01e62c1e58381e09627196432a828b06352c1e128817c95fb1f243aec7bb0eb919d663c8617055a28b43218b1315fa180416d870b0e1e1f1c39086f70f9e0ad40eb81f1160e328433a4b078c8642b42f085ef0cae324c5838cbd09ae) (ReplayFast.packedGroup 6 0x138a8eec3cf034e109a8edc3cf084d476605580bd05412f665f18bd9094611cc6c151d7824245cc6d143c18b1a0f028eac2d320c1474e33784a31319441613991048227044c69e51d1879a370a8e7c4d50859473613982d50022004c0ab83b90441472e107912ca393422c70851c788e61ada899d1331c16100c70a51c59bea06746bf51c38d5602928e0c9b11bdd46e618582d514b10be605f80bd0b860be28d9c2d509ee2ec2884d0f51b2243760dc8d02a1a7101420491088ab7376c2ad8dd29b8f0b545ed494d880a10246f786a7a11637b217cc94d03360be41d9c27904ee37e217cc0cf129a066c35383b302fe02f405882f91b4637e471090d300de029435587b30d3a371c6e5822b037e36e40ff803d00d1371e1d98da300de05fc86980a50d5a1ed437086c1017e02ac05882d50372086c11690d502a2055400880030946385484583c91c160f3c89d8d531362439c70d42f9819e25340cd86a707660be46fa8da11b8e372416a90dd080e102c885d10b1c2143766e38dc903720ecc6d0806f02fe02fc05880a50d5a1abc3da87a30dc21cb4110858d1c22422c1e68e070642445a6e3c3b31b4201bc0bf80bf017a02c41158033037e0f346da8e1103fe00f420391a085f3033c4a6817f081a371c17c91b900de029435787a30e5a43748d951bf861630428d9c0bd237e46cc10181ff1b4d46fe32a865903360c6c05e80b1036606d48c8822b1b4e19bc6e1830b094630428d9c40d02fe01bc32a865903360c6c68185552366151c05f80bd016e02c46f68dbf045600cc1bd51b38cde46cc18591bf228146ce037840d182246cc8dfc4a31ba946e632a8659129a066c18d840d076605fc6cb8d930cde080c185889523650be64a6819b1b8e10341d9817f00e20be46cb8d9304060c2c8d94dc7881a033c1d9817f017e02c46e38121237243d46c89173014a163484583cd0d5e45146cd8321237b1e8c8ddc72d06d946e61d9817f017a37345e48d411b1e01b401c81ff23430294881c6ab0f661a740344dc7881a033c0bf806f014a1abc3d1872d05f2437435887930ed21aac3d986a1129a066c05e80b1220646e43378dc70946370c1138dcd045a46846a651b980de02f40588dbf044e373411691a11a91371e0bf84e109ea13dc8dc8dc11b8e0e146e251b9876602f432c8dcd02f2069c4c65103881a033c0bf806f014a1abc3d1872d05f243744a6819b0bde179c1b38567081a05fc03780a50d5e1e8c36b86ab0f661a8405e80b10aaa43bc11582271b9a2f240d9822d03ee07fc8d08d42a1df36fc6e1866f0946330286ec0bf017a02c41d783cd00660c84115911722d50be620680cf02fe01bc05286b10f261c4c35787a30e5a1ab43da87350dc21b0435587b30d4225340cd80bf016217bc2f390dd21160f342b3832105f210944d891171a9605948b142f98d4e253432a8505016202fc0cd840d02fe01bc05286ad0f6a1b0437087350d621e4c38990dd07920f3c35587b30e821a84877866f05aa0be45fa8be9035213dc2aa9162a1df37c427b8426a1bb01bc206817f0c8643748c88d0d1bde128c870c58d17be087466383bf07820b5c33491b8a1bb190c33782d517c60bec5fc84a30942126c2c585831a1e0b0616082bd20c12b262c68bde929b1a9c09b83b302fe02f40588d731b1201bc56490e1129a35dc1158033037e35d40ff91a71b1a09e486e8d0301a2031c8778d78a1bb02fc05b85470aaa0dec6c04d03a1ba07da4a6c137017e02f44a6813704e21a9c6c490e115920ecc6b9806f1a0605fc32191031b06128c2c68cc717be19a416b80cf014a1ab43da86c10dc21cd410e83bf078246e62d2801106520cac830816702a5440e1d98d7300de05fc05f80b121160f346c083210aaa0db436dc72d0f461abc88146a7826e0ecc0cf819d1afe35cc353820303fe35e46ba8bc91aee0b548d38d8d0db607c459c85af16651b6e09b819d0d4e080c6bc91a7076635cc0cf8d7f03fe35d45e48d7705aa2b240378277019e05fc36d916d9b1a17bc2f3822117e21b842b387b521161ab46c1840701491b6e0ce81370d4e080c6bc91a7076635cc0cf8d7f03fe35d45e48d7705aa2fcc2f785e71b1a159c2c6908b1b051a9e09b819d033e35fc05f80bd0d4e30948a0894d15920ecc6b9806f04ee033c0bf91b90db61dac35980a5076e102c8b68d82a37309dc0fa82e705d6279a353c137033a2b241d98d7300de067c6bf8277019e05fc05f80bd0d4e07dc2a391bb0b8e35e46c685551b02422c6c18407014a1aac35687b30f6a1a8437091b91aee0b542c68220a3770ecc6b9806f1afe05fc32c865505160c6c8c991a71b1a16c48d94ac9817a02c40d981b9045635da353c137033a067c6bf83b31ae6033c56482770da61ecc37586a7052e4322353c19d026e033c1d98d7300de067c6bf827702fe1b6c3b586b3014a1b5c3d187110dc61a9c05f80bd237235dc0dc82d505f208842d9894ca3730ecc0ce8d7300de033c05e80b1044e373411691a11a7d2b26037827702fe02fc05e80b115921b6c36b876b0f461acc38880a505ee0b546bb822b00660f346c18407129946de1168226a36b16346df51b384f2034405286ab0f661bac14b51b18f761e742ee51af85d2272a8d6c1b905aa08b410d51ab8e82109a8a0d14105ce0bac5f14b3d967a))) (q (q (ReplayFast.packedGroup 6 0x220c04889a49107352c6a185b98aaa07fc896458b8cde00848ad806f031a0b941d980a50d661dac3ca8ca1094315542dd42c180f601bc17c8dcb044e08ac1168033037e0f2c6dc83cf21da00f40428d5280cf128c010915b031a01bc70a888300ce37bc13f80cf2449019e01084a31c2a19bc2dc8dc305aa220c13380b922b6063403782f903720b040528067057e04bc8f1406785f61c443d186d700ce07d2160c4a30cde0b545fc858b0b06343c24d84a1031a190c35887930e260b0417d45b98042456c037818d1106099c251827d1baa034470a82831bde19bc2dc88850a9645241c38e12910b0294359876b0f2a16ea441c5b90042128c70a82f91bfe489c8fc8dc305aa19bc44288830186039490652278042128c6ff8dc30b720be48fc8bd98822380c05d82d5025e2f62910c0af0545463e70a85ef0bce48826ffc021094638548ad818d00de47cc06880c71baa37346a645b98042128c70a849b0942456c0c6806f1c1a034c6ff85b91b86463c6f7827f244b3754911c20322a548862b3914917e916e68ad806f031a38340698267014a1acc3b587951c2a343c321828304fa37bc6ea866f040616e45fe85bb14b60b4c2a9854f0b3e41826ffc4a31c1a034c0108e1522b6063403782f923e6370c6ff91f8a43f383432a920f8a0a13dc5f451f380f208ac0df827923e5463e2518dff9c2a0b5426cc66f17f90086037802109b2463c03d908b0836481c1e68e071b920cbc6ff803f241e385c4d88d51018e481413382811bb208c40dc8203043601a434f86e2a41f01bc06983fd0b86099c14082871bb237d4101818b2341463e26c802100de38449078415243e099c1408287050a37646fa8dc901a206e4101818b24420edc8c75221882a482290fd177241f1364708806f1c2e034c1fd920f0182099c1408287050a37646fa8dc9040606e40c59208a41f483c2e1521d87f60c9c1b6520f89b2384470b920f243237d290dc30f1bcd486617c8306a41f136420f8e07064e02d41fd80d300de062c8738dc904e6029435787a30e5a45be1b691038a8e16fa873c22b037e09dc8818db489b3439c212916f050a0a0413380c10166128c0c6802100de483c84589b1079a0c8490992150b7a151c90b84d91ba5485e204912aa42b03440638d46a427128c0c6806f23d236ec8b580c70072102410191a0a41f0a1414082670182370c6ea80d109b3080c26c51cb81a210242a691ca89b306e42de85471a0613645fe50e7a2de0a1c13380c10166128c87391df1bde37c41e483cd079e0c848fd50e7a2de0a0413380c10166128c0c6806f21ce483c84583c9079a0f3c190918b031a01bc9098dd71c0a080c06884092259484e0c6806f01a60ffc8fd8dd3037248461018d02a41f38346ea80d307fe06e41019209a316340a8b7c5c322de128c17c841b23f30c1c6f7516fa2ee45ba8fac07904560094904516fa40a439c13991f909460634010806f23c6383407580d307fe029435586ad0f661ed43a086c10dc205442e18e0d01a602d405781b923ea086a873c4a3031a01bc873916f00f6106c01383cca3f345dc8fc520d9baa370c17286590caa195c06f831b1a9a09848dcc2312371482632c865700f2089c11580c3037e48228fcc05f004245bc139920523f2170a905c3ff01a610b42648370a3f301bc2518e0d01a606341ff80a50d5a1ed437086c10d561ecc3a0805f05f202d405781b9043647d40a880e7025547d60b08657045a47d4049809900aa0fc28face0d07fe195c1f98d4d00fe2f1c2658426a2df128c0c6806f21ce481c8fc916aa1cf38341ff91f4804305340a7802121ce0a1c8b78df4a1cf0be48b783071be900860a5814d00de008487384252416099c1408287050a47046df894d1b9e031c01c82311ab20202901c0270185439e010806f0cae480c03d841b07920f341e78321065e0fdc03e920b04ce0a1c8e090e723bd482e90292038042128c17c8def23a30a1c183402189460b5490180250042009c05c80bb045647428b7c06f05aa372403c8285240e08ac70881b3037e09dc6da81ff007a45bc8bb8e16a2df034c1fd8d03014a151c35685c70f6a107c341916f1c0d481620d85c2a407128c0a6806f05aa480c6508079050a08ac0d981bf240e380c90284110b85482606f8264a40f01e4142822b0066106c1e652059c0638346d7841f01a60ffc13b81ff0b8e151c681520385aa05348fc51f59b86383403c828501a647d28fcc409094601bc8fc8425082a47fc6e191e900f60f240678039079e44ec900c2670b8547fe20a91fd850a170a8fcc409094601bc17c865723ee01ec20d83c9079a0f3c0198321065e0fdc03e91f923f647a4142822aa3f701bc873c0d321cd47e6133826d018608ac06e8dbaa3ef370c0678079050a47d611581bf04ee47ce6d79103814a07fc01e9102a3e338842398d8ca3df36fc6bb8dc91b9611cc3378c88a3db35444d88e16a3d7354c4d88e1a97b33854708866f17b147066fa8df11a92128c8e051e99b9235146e284a31362370a8f3c3eb074d47966c68df901d60b540ab51978cde465a86acdf921aa0b541168157001e086a35ac6b50149478e6c484a31b0547868b584071b95477e6f68df52116128c6f74ca1a2d6128c6e444e3a1ea138c5f1815701d63282271ce1905aa35dc6e4866f08e6) (ReplayFast.packedGroup 6 0x482e89a827300de062c05286ad0f6a1b8435587b30e820b54010920b09aa0ed4215520b85f213bc8a9c4130842386a26ac4d5084d44d60109153226947ee03d841905f213ac1e483af22d60ff42188dc4a2a70be4875513580420be41609153226947e617c84eea26b44d413d818b004247040a491f923f5480e82c8e02a3f700840c5806f04f6029417c91eb00f20be4113822d20b21aac3d986eb04f6374c1018292a3f301e413d806f0316029435787a30dae0be41b391ed2292375410181f703f206cc15f822b1b0602e409751ed80de0ec28f5c0c109dd0ec603c80a50d5e1e8c39682f90aaa487427780c1082608ac6eb81b32421052603c806f014a008417c827d1792136c113822b045a06cc0a490591c061ab43da86830d561ecc350806f1b5a352c01e83b0829301bc052814923b715540ff8d0282931ab43da86830d561ecc350806f1b5e350c1938039029202028e0c27b00de062c05286af0f461cb417c8dc3237641646e051bb85f2155490e8dc522c7104c277513580420b0417c913522a7416489951359b960b941d9818b00de029435587b30d3a37fc6ee9125840601e417c8069007200f42778d531b7203048924dff8d5e1e8c36b8dcb00f20b941d982f9233e09f40ff81b5045607d4012802f057e37860948d8c9b9b343c7018dc107f647fc7024d0f88060ff46e191ff1c1913666e08dd300f20a141158203036607da160c2f904731084277406781d60afc35b40218042019c11c908b1c0e0b046e688791bea06047108275081601bc0dc84d90aaa343c68148799b9a01bc0c582d510f1373606380d323d921e671082752116381c20580a50d5e1e8c36b887897fb2ff42d78bf693c70f2c1e7842890f3388413a8e0705f217bc2f38567037215540fd8879057e04bc6c442c18042019c71082392116381c205806f1b9209e42aa82c1094237d40c589e28583019c6e4823901a20b0413e8dd893c7422c70389e3225a343e1018dd893c701ec13e90e68473033c11c458b9c4217bc2f38e070aa7159c2a7c55517e1136e13e8dcc847300840338e211c22101c11c8df5094237242c6802100ce3884037814709b237641018a2f22a6136c4f144d985f209fc90d830289430be483c42398042019c710840700de062c13d80a50d5a1ed437082391b92163416a842b8372088211cc06700423884203806f031609ec052849d094a10ac6ec820304710af62c49060847301e413d80a50d5e1e8c36b8d110c86296c1168229036606fc68181f51b6a154c2a782bd04724182215c0790d5a1ed434186ab0f661a84033806f04fa3734113822b1aa208b40d980390763343c04083b10293052400a408780f6021a1f4c0a50d561ecc3a086af0f461cb403d842d085213241e7836b06420f2a043c36d06e20c8426491db0795019e0438067004210ac1f484a101a2031c06991c104fe458a250c02100ce021c21583e9110a01ec06083cd0642099c845915b031a01bc05286af0f461cb426c827f0942155490b44d98042221488b91de87d301ec06083cd0642099c2f3908b0bde159c8ad818d00de0b5426c80a5018e034c1f491eb0cde15545fa44d984ce063426c86b10f261c4c35787a30e5a179c2f7856722b6382c2c584d706d510ae0678087004237fc442827500ce422c03d915b031a01bc05286af0f4610ac2508de123f2103c1e683210aaa46ea6f0d15b00de06344428275014a1abc3d1872d0d561ecc3a08555241512864428ded2446374a215c02122b601bc0c680871bfe221413a80a50d5e1e8c39686ab0f661d04033908b05f219546fc91f90856483c037818d04ea02940a584a08857422c17c842b0d6737b4181830f1bc1128635587b30d9a0be425084f722691286359876b0f2a09d42504df980f637e28fcc2f9060e37c289acded06060c240d84dff8042019c043818d00de0b5426c8dff018e034c8f54dff837209cc2f3908b0bde159c03d915b014a1aac35686af0d621ecc3da87a30f261a743a086e10e5a1c4c10d8dff1bba47a4118832f1aa60fac1e54dffa116382c03d915b05f2162c2158e1b1bf3103c0728883a4060f322c5cbf505f607c44f3442b80f6135c265836b084e0c841e783ca810f0084043888522b60634037858b0856099c141827d23be373c2aa80d1040644b2215c58b0042021c4428067058209e403d822b00660f2c1e783cd081e06fc113822d0bce422c2f7856722b6063403780a50d561ecc35087411a1e220c1f580911bfe132c89a842b0aaa3812442c2191bf1162e0438dbf243200846e58279010e36fc650806700f6030413f83c9079a0f3c19091fb2425021e033807b010e03041e6803304ce162c13e8229110a03440699163a42a26c46eb48858042019c03d83cd065e0f248ad818d00de029435587b30d3a47a43378dff084a2ff403780a50d561ecc350807b0296458c2aa88849bff195c1fb80911bfe26928f4cddd1c02080c876c03f00d1162e033807b010e03041e6832107920f3c13380211942372c8fd858b018e47a2043c067010e0b0603d82f9018a034406380d323d208ac01280c3081e375c6e68d4e810f008417283b300ce422c03d915b031a01bc05286ab0f661a84160866f0b16089c1158033037e0f2c0438dff82962ff2687c0390109021e1e7822d014a1aac3d986a1010e)) (q (ReplayFast.packedGroup 6 0x1b0401082f9077e0b540ab8bdd01ce03ac2aa8de0877f01bc0c580a50d5e1e8c3968dff238215545e4912d243a07fc6d74011804201bc27180111bca0efc6fa8ded031a422c6f78d870766221405286ab0d5a1ecc3da869d0e6a44848dd4de587fe0fec88543bf8022138c0108d8707660cac037818b077e0292334c12b23c90efe84586ad0f6a1cd4010806f077e19a416a8be31bca0f048b74669a1161ab43da8735004201bc6ff91ad21cd0efe35687b50d821aac3d98741031644ba195ce07235a382a194c0a50d561ecc34e8069000a340a008c4e3004201bc32180b501820fe47008df51a1a37b40c6908b083e37bc1d98885014a1aac35687b30f6a1a8436086e10e6a46ec003801100260ca41958157239e36fc16b858d198e08741df86690b4a0f4c83051cf89b6089c6a4822d07aa02128ddc3c1077636fc1ea84db1a9144868458def000e0c940348deb040e0e046fb4e0187f2138c010806f031644841d980a51c0236b28b7c66f1c21439e7088dc90776136c1ea8d509c03422c35687b50e6a00848b78e0121ce46b63378ccaa1cf062c1fc80c1016a008403790e69c031ab43da87350d82062c1fc80af016a008403790d11bfe0eec16a83cf07a20f540aa8e011aa6058402a8094a1cf439c70883c11b9145be35687b50d821aac3d9874103160fe4897c02100de00440a981a7085936b60108e071c1619bc5f182d51b822f246d681ff143144860c583f9018202d4037841b083e380c13b80a50d561ab43d987b50d421b0437087351bf60eec00391cd1b82136c1138d4b045a02126fdc277015e02d403783cf07a20f546fd8d4b09b601546e091ad012d32b60c5806f000e47340348dc103fe2f246d644e3804201bc2f785e706ce0ff42718d870766159c6568df5110a06342aa80a519821aac35787b30f461d04396842d099a378a656c4e31b0e0ecc1fe806f031632b405251178cde3302656c3fd06ce361c35787a30e5a378c35687b50d82062c2f385ef0ace379421286550a0a0ff465691169bcb109432a8505004238846ff8dc789ee371a656c02100de00441b48153034e32b26f1c36706d60dc419083270856452470a44e387fa0d9c010806f0bde179c2718df5031a378c44283b30ace15540528cc10d561abc3d987a30e821cb421684cd06e1378e06083fd004201bc20d8def064e2ff4881921c97fb1cac39687b50f461cd435783bb014a0f541388bc79a92136c6df44e387fa0d9c212806f05f2062c5e383b3084602945fe8de300de062c05286b10f261da435687b50d82030405a8021028e138c8f890e7179208ac2398d750366476a5fec6af0f461cb435687b50d821aac3d98741031602d41fe802100de0dac1908011079647740a94bc783160ff40378bc717f9378e05d812e97fb09dc0524bc7883603041fe86ad0d5e1ed43d186c10e5a45bc5e0c18b004201bc008832702ae0b548fb4021819e0082359d14b1109020e2f785e71781008601082f9010613ba215c07b0799020e21580210bde179c20e8421110a020c3598bc19ba6159c1018bbf945228b42d78a328d670be4060842b004210743598083885600842108885083a104c2f785e701062efc6eb85670aaa080c5144bbf85f2030421580210826020c6f88303061e3792041c02108422f042158885010609d420c841d07f201bc2f785e70ace2f1c2c68bbf014a05345fb4bc79baa45241019120978310ac0108419178237bc36c8de297832f04215802108422214680808297830fe4037842b00421084442808304ea05340528bbf8d561ecc3a091ce810700842108413010610ac4428419083a0fe406080b5028e17bc2f385670292089c1168789029a2ff45f9478984f201bc8f68dd50d47080c52d414980c636ec1018555225d020e21580210842221420c841d08260fe403785ef0bce159c041878909aa052426d8279237636cc34941498302052226ac65700fa0f541f98bc1178e16bc5df4083885600841fc80c100de0be40a6814b09aa020c0a484db1b7e0c0c1878dbc829310ac0108421110a10641fc81491a89135621580210842221420c83f91b86052613c8148810700e41ea80830d461ed43a184d48857033c2155203857e44d62c68b329bfb104c20e8e048aa7383470d858d0aa5353e6a784db1b89341e6e584db1aa534062c68bf683771b0437087350375154e1b385ef0bce154a43ec07b08320f3419783210062009c17c84eb0792361c218806f05f2375c6fe81b9040600fc034869d0f6619fc00a80eb02523612215c02105f243ac01082f908560fe4277455b86162eda215d13504e6062c010806f05f2029435687b50d821b8439a842b0ab606ec901455b8856008417c8557843e13ba110c5471a06080c103855a80cf062c0378066843f10742108e0a837b02bc06082a083770b54139818b00de190c252849d239a16341de822110fa087c5fc83cf0b4a003c0db81bd037608b4335815102c201fc8308d011a0e014c04d442b8aae16b41b3913504e601bc0c580a50d5a1ed437082d50bde179c2b3842b0f1345245f9442b85aa09cc037858d0855155e907913504e601bc0c580a50d5e1e8c36b86ad0f6a1b8416a8021098e190c9058dd50372080c110821b223a167c28785910aae1e243dd87c90ce2279a907c02124163854906c4211b0d) (q (ReplayFast.packedGroup 6 0xbe446684d90766439c097802100de001c4428cc30f12080c03c85471bfb296c681822d2301001e26c83b300de029435587b30dd6439c0108ccb17c20ba41018296800701a403780a50d5a1ed439a86c1004200dc003800300720eec0a9911f1aa60f3c0b0822d0135330e4428ded1b7e422c700414989b204bc0108149083a0f24010812f09b2439c0a4908b0766030405a806f1bfa22146f782031986296c2c6822d044e36fa6fec021025e13640a4841d018202d46fe9125844e4486116911f80de0084101914121ad37f626c812f0042051c46391ad1c3237f20a4c5ef0bce052470550e78022136409780211b9e374c6ee90e713c747e44f150e78022008420e89e3a35a376226cc2f923a204bc87382f909b2233409790e709b20044037911f23fa09ac4f18dbea23f04bc873826d025e439c70384d9802201bc0608421083e0f246f682770406029435787a30dae440c88e84d8a1cf00440378dcf1ba6062c20f91fd1b7609dc4f1c1b9077f08842de412f804217bc2f38367077e04bc10c81498ace1e22097c3bf02920d9c010806f0bde179c1d98567025e278c052412f86ce179c2f7856705f21abc3d1872d1bc613bc3c491f100be0be409791f0a1c30d9c2f385ef0ace373c6ee8dd921ab19bc2aa8cc0877f05248a5814905f223340a4801100de0be41df9199014a1aac35787b30f461a7439686d71bf637f416a8203065243640348547000e171c1b580b9024a04bc6bf4dfb80de00448cc80a50d5a1ed4360821300420be4651887302ae039c0758dfa877f0efc13583bf0292381e037820323160ca21dfc0111b9e36ec9038285077d38066f78dff8b1a330a6fec02117c135f66ec84731af105261b380210bde179c6be85670292278e0c588850f13332c66185af197d052606082f9060e00446be85b90292084c010878906ce179c2f78567194637742aa8bdc8f1301bc05286ad0f6a1b0435587b30d3a00840a38203065201a42aa8003110a38640ab45b9876609e410c41498022030405a8147084a35f40a48227045608b4019836700de029435587b30d3a1d042dc89e308461e24892414986ce179c2f785670292372a2dccda70b7237726bec0c105f210846be8307079135f606082f9060e35f26fdc12b1af1378616a89e09afb106c06080b5002201bc6f08d7d045606fc1df8dcf1b5209ac101803d23410efe0378277077d378620d80c1002201bc8cc83bf877e02926bec0c1002201bc6dd8dbf04da080c88183289a2741641954bd99bfa2f646898d7d1bc236b44634de19be210446f64dad85aa19bc5f14d7d97b2386c2088e0a9a2737142088dc097b3105420f8e04978302946f086ac9593108420a8e16919b13bc1e448c79c0e3724710908b05aa2b247084879804201bc7108dc910f2231c708489787aa225a463c32707811a9e5f18bdb099a2f3a1e4c18b031a37d21dfd1030d5e1e8c39686ad0f6a1b0490e836d178237ba077c4f71961004600880ed85f2026613f83068023008404c801107f2361c8c280ed0d4d004600880991be20be407791631be903be00880991be20394686802100de0be4321818d01de361c1d98885014a1ab43da86c10dc21cd40768ded00c2422c6f783bf018609f46df81b921c10efe03c91b5118d03b644285ef0bce0d9c07640ef802202646f880210bde179c20884151bda159c0ed88848133008417c809907f213bc077432b87f20be427591331c0a01ec21883c881df03bc8ad8e210816101c8e4832a81df0fe46c34099813200448fc80210bde179c20e842122a637f4076c56703b502660c5806f002203b46c383b3014a1ac43c987690d5a1ed439a802101de0d9c8458099077e0b545ef919717c50efe845836700c2062c03782f9119a0efc8b5827d23e5233670b8dc901ca32b21dfc0610316361c01082f90cde23342708bd9018609f46e284f1004201bc1df83bb079e10e25ecc1470cb2039406e8d4f02f21b460b291d2877f01842f785e706420dec2af857b1afa333204cc18b00de029435687b50e6a1b8436080211c3637fc86880e505aa06e48e683bb10ea055410d83cf00fe058411680991aa503be1d98011004217bc2f38567065603bc0edc555197d03be35687b50dc21b040c5802100de386c6ff80e505aa43540aa40ed83160044010806f016a03041df83b3014a1aac3d986a10da203b46d684111c2e386c3378be305aa37146a78bc90456089c01c8db1003a00bc0d9822d03fe076c040810502c204446b640ed8bde179c1b38567031601bc05286af0f461b5c06080b5004203b42aa8bdd19820b54178866f1b92447c0fd40ed831601bc05286ad0f6a1cd437086c100420be43218e211a26386c6ff840f17b20b548e68bdf17c605540ab83bb0b0e163c33684c301de03b483043bf818202ec0c5801100de0be420d8415083e383470b8e0504ee029435787a30e5a440c88c812f1b09004600883bf07f247e21dfc3bf00220be4277802100de107421084191bda22146f78555064e48748dd872b1bc31ed439a43bf877e0fe41fe840107f6361c86843bf80220be41df84ee995b01e413e80c289c701ec1e443bf802210841d9806f0316029435687b50e6a1b8436086ab0f661a742f384210bde10742b38419017600841df8e031bf632b41dd43bf80de062c05286ad0f6a) (ReplayFast.packedGroup 6 0x63c6c68d83151316346bb4a13a20a284c2aa8a199b1a04cc6b84a1381a60fe400883b98772360a043d17f06ce030405a82f902be00bc115910501e600c4069842507f2000c0a4842307960f3c1f4808723de01c44f7c0a521661aaa1f4cd89026635ba043d10501a6021c4a6807107d125362aa8dca810f0d9c2f385ef0ace4414069872900e2021a394cdcb1aee19bc15f8b9c8657000c6d1827b06ce034c1fc81210bde179c2b385550e5245cc20c8da10656445a394c0031792136c6c78d4103fe1ca2195c0031b4615541b385e70bde159c13d80d3084a0fe40a484231b4219bc4708087814a1aac35787b30f461d043968086858326f414082c10b850bce32b807700ea01ec6a083f3112e3672160c32b1626033c00182f9016a0fe420d8421029227bc1608d9f159238348bf815f00e63614073847319122f3c179894c93df000c20f80b505f2278e6cd917f02be360407989e1826635a24a6c2f10d6d1cd639a8d768583000c210814908360fe405a80cf05020be44f082c11b3a384413b807112992786001842102920fe4067828104ee0082195c32b137b000c8cd8d9700ee0be44dac15f01e604cc6b3487d80ee43940af802301e621f4061432b8502033c19585c2878304cc6b643b9826635aa195c3c100e209cc001842102920fe405286ad0f6a1a0c20f841b016a2c4c14083b9136a0cac70643b980e2000c09082f91b36380c0af81b90772039c0798015007635a24dac0030842052420d83f9016a0be40108d9d1c2225368bf815f1b06039c466c2bf238d0f0658983c090fb03740be4873a2fe35dc03b82f902be03cc39ac1331ab91366874869c8783361c1e08281000602d420d8421083e064c160814904ee0caa1e0c0c701a6353a195c07307f20a0400180a50d5e1e8c39680211b3e2b24881917f223236120c9c00305f2366c0c98dc08583000c17c8d9d1b86064e88a815e8293063c0c98d8922fe3682010d103002301cc349921c8007033c0014007910a17bc2f385671bda155465e400380420be4008800307f2028c00381490432055c160840b15120f048f04149800e000c1fc914a800f000c00880210cb219540a484d902ae1cd400184d922b6001c8c288851bea422c205832a89b3000c1fc82f909b225342778df489b313640a480110042196432a873585aa0c6c344c30b175d1366008814900060be426c8dd3221e10144664669a2822cf226cc003000e004420184091baa21f46ec41498006001c008802105f205248ad81570942102c2038d132215128632c8655110a0c6c101830b13dd0b06001915b000e386c70b840b080e0cac8458e0c82af44446ee4149800603a40a4916b080a0b046e441498812343c8fd8dc881d30fe48fe40038042052400180e9043216e40ab83c18406018c2f785e713c2286450a85af042e16344da8a1282af004400180e90b7208640a48007004201bc0a382f90bde179c0ab83c11512080c50c8a150b5e284c2b3836722d643e44de80a50d12296a1e0c2f90006076e060830682af12846e240e98006020e14392188007001c0c08149004201bc04183b3014a1aac35686af0f661ed43d186eb0d821cd436b80e90006055c6f88ded110a422c6f783c1064a0df46f5415787660604037802105aa055c073887317c60be4101911d13c619a2001c0e9000e060403780830766029435587b30d3a05240018df11bda080c1be90ed1bd5000e074818100de020c1d980a50d561ecc37581490042080c26c807903b6000c50c89e38b5e2f7c174829680070524101806f014a1aac3d9869d0006434226cc0e90106052400880210cb219546e5916b075e4704463866f063646fa0edc079014a1aac3d986eb1a0606cc8a08229045a0a42074c007030201bc04183b3014a1abc3d186d70d5a1ed437086c10d561ecc34e814900420d9c0ed84d901d20b5444282030aaa4472074c5e70bde159c008802100de2f7c5f1887502ae05545ee800f01d205842d7821b1ae247a4116823100b2354c06f809289b3020c1d98181029201bc26c8dbf110a080c03c85551bf921e60d98229045a296a26cc08303020ecc26c85e70bde0d9c2b380210f120084008800703b601bc05286ab0f661a740a491f923d238848e583911c49136601080070106076c2f385ef06ce159c0c0806f0766029435687b50e6a052405a80c10826103c8928dcb10f2155487741db8bce17bc1b3856703b6386a041c18109b2020c0089199029201bc05286af0f461b5c20a82032319020e0a480070042020c6f844d98292136420a91ff240236fc0c58e0689b305240038dc51be209dc03c8285044e062c8904149800e004401082f91bae052426c8ddd13c6374c8878411151236ec2c68a15040e0e1c6ed4a89850647d24f1cddd0cb217bc2f3865706ce15542b38cbd17ba284c0ff89e30426163410b8dd5151226c413049e39b760a0c6d344d982920b9400380111bae16b420a86b28293001c0088dd7029213646e984111b9e377401089e289b300440a480070042375c870841323f105260088dcf0316001c6eb91ff1bf636ea003c00707fa10041fd8de505824342097c2d5057e2caa041c2031bc1001e01080070406285a003c12f0022136400382190292020a466d0591bb1052617c814920f236ea0a4d08b1baa00846ff40078292))))) (q (q (q (ReplayFast.packedGroup 6 0x4417c808300f6000c0af803103b60f32001c01100060be401090791b21008601080031b26080c041908b1b360ebc01d80a1013a027c00880870432451487e911c810f004414392048107004417c808700ee057c0179113010e45fc0088083043200ec00181211b661634835408381060042043c01105f241e400882f9010d00ee06780ed00f60be401d815f00620f3406082c0807703b4010908b0022000c2f785e71b36364c101826b007608642b3840b0aaa4424400916481db033c00882f901da099c18340ed80220be4076807702be00bc88982f500420044001812100c60cac10c803d0816101c2d885b322d6080c4f3821722790cae17a83f92296004217ac01105820a0c17a807100e6370a17ac0030242008400882c105060a1c01e922304310b0617c8307002103b6010801105ca000c6c98d9d01da0fe420386b281db080c0018d9d00e6004417c9165010f4744509402181da00464de802100060be400890eb02910046010908b00f6000c17c89e30022008413b803b00f60be4160917f02be00c41e68087081e10646c28e1b1c2e0afc337847316e50b0613b803b075e000c6d18d93228a102c0688203065243f4110c00b03ed00ee00182f90836481c2158031065e42fc6cc8d931b2200fc068820300d21a743d986d32319008601d80210022000c17c83b3058245fc110818f029241646c042218022008401d83b3058201dc17c815f01e645fc1dc80210766004401d82c10006048411082f502ae101c1db84a085eb460c03b82f902be03cc067917f05ea01cc19542f59af204cc6af42c180060be46d18a131b2636746cd8073080e0b0482c81488583080c06880790006029435586af0f661e8c37586d7058235cc15f887903e90b0610180d100f20b040178229045a0a4a160c2f900c204aa110c003024245fc09b821f9512363201ecdd51b7616346ee403b8042004400183b3007a00ec0a482c1010e2cf201dc01100420ecc01e807705f2057c079802f22fe0884277802100220ecc01e917f05ea01dc17c815f01ce033c1b391330076087c8c1832b845a1a8a17ac5e706ce17bc2b380731c2a360c708914908e622e210fcdd5219235e46be80730d6d00ee01e917f019e0d9c899803b043e1ca46ea807103724524908422181820caa01ec3670bce17bc2b391330006368c5098d9d0aaa00f45f982f519ed00f62aa80730006364c10180d1076236843378a2a80430084160802105f213bc0088021007a0efc03b917f05f2033c0af802301e6170c142803104ee1cd44f0837b077206e40388221080a0fa21dfc27700060be46ce84ef000647f46c881b900e6364c06881491b42434c1df43c1893e1264830403d804200f48bf82c10022033c03b82f902be03cc2e1828500760ee2160c00305f213bc0a4403b864e100c0398277014a1ab435787b50f461a0c36b887300ee0be40af80f301ce45fc0dc80150076357c6ab8203057e436201ec0210006367400880031b260be427780030406170c1428d910372100c039826d01a20524904402180220be405a841f007a45fc0af80f313c202d417c8011007a057c079917f082a0b0401083b885830f046c2402187f209dc00184210292033c0608020807b000c2108149082a033c20f83f90182364c6ce8d9f1b3609b4010401180060be40088d97233601dc4da4011807a000c17c8011058201ec84583cd1b3600c40af42c180220b0401e82f90db621f4277827d22fe1ca4396910b1b0619bc15f8ba68e5b01dc17c815f01e645fc00181210b1a1cd2394c07705f2057c079917f14311b6e00182f91b36368c5098bc920b2363c6d081ff0cde28ca008c03d05f213bc2f382c10bde0d9c2b383b3007a000c17c814900220ebc03d83cd00620c8485f8da31b424514205866f06da238436d40118bce0b042f783670ace0ecc01e800302420be489980110e5a45fc43e827d043e01c45e7858d229238446c1866f0e512f3e03b82f902be039c8bf8003029236348f882bf019e1ada396c5e70bde0d9c2b3800305f2367c6d18da114260394337855500f209f446f80c280230b041b39133000605241d9803d02420be4069801100ee45fc0af887d01e609f410f83e900e2029435787a30e5a378c50c847321f5004606983672266000c6d18d9d0aaa004243ec65910f9284e00191d6832701c435b403d800600f459e80c1016a0b0417c8193179e45fc0af802f01e608ac509908b1bf238125e7cd9f0822366a59ec0c1016a000c09082f90826454c20c8d9f1c1a057c2c6802f045637120c9c5e7058217bc1b38567007a030400182f9032637e470d8d9f1c2e15548bf866f1b0a1ca62398c9c8327000c0a482c10766030405a82f9032645fc0af802f01e60cae1158a12843f179c2f783670ace37244a6872883270fe406080b5000604846d18d9d22e601cc5e484db0456363c6a081b3018e476a01ec0030656064c0a482c1076600f20c9c0c1016a000c09082f9043e416420c81930b1a380a01ec0c1016a0be401e917f02be00bc079822b1426422c4f0c9e11b01284e00181210e6a28642c683b8807b034c1fc80c1016a000c0908d9b1b46422c8b98d9d1792136c11380731b1e350411680a5007a0f5489c808486570b041958087818202d417c815f005e08ac079917f0006048404384191426) (ReplayFast.packedGroup 6 0x34fa168cdc51a8a35dc1ea8165057e24d20afcd511c2e02860b283d5128d027e32a8505000641a4699815f1a5d00ee5998b2b076a2c9a003c06f004205fc05f8d8722660ecc01d8def110a37b48c88327013e35fc07580070b1a36fc5e38bc91b52010400a86830f6a1ab406480a4800f179c05f8d87110a37b42aa80031a4e17bc2b38659000e2fc40a589990e3205da04fc0bf1b0e22146f685550bce17bc2b38659023a471425180070b1a36fc5e384db02ca05e44c4403b8bce008405f8d870bde159c01d8e1522920bd405f8d871c2a45242f385ef0ace19640ce8e110cde463c66082d50296370c4ce84db02f100ee04f8021017e361c1d985e70bde159c899806f02fe02f40588659007602841688bc909b608ac0bc81b30656000c15f8d191b0235d469f839f0aaa03246c582011a050cae1d8832b073e38221d8cb3116f2052c49e432b800634ac68a855502ca24f2168c5e70bde159c16840a18bce17bc2b380030cb234dc6c68e0b073e0afc712854d16622de470c814b09b605e449e409f8bce008405f8d870bde159c04f8e152292028417acd83057e2e62050ce0d0caa06742828e1109ee19bc66d409f804202fc6c383b30bce17bc2b3803b013e136c05082d185a20afc1dc82d51aed0b4616882d5226905ee0018d1f05aa0bd2050c5e70bde159c00186571a6e36347058e19057e2ccc5958b31076a0caa04fc5e70bde159c899865707e6027c32b83f30932108c1e6409f9b1a386c6a9809f057e0f5416a8b268077008405f8d87017a02c40ce83b101420bcc01d8dc8813f01bc70d8d07233e0f540668041227500860108003093e346a010c0210006127c693402180de027c010807904fa08ac0128227045a136c5e4818b02f6128424f84d48a9f0f345cf85af174d1356001812f1a59128607284110185127e010807904fa0bce179822a825f000c69b8407025d126632b83f3057e361469f8d8107aa13542aa82f118990f361e68b78884715547028d4b07aa2d4c2d78b58879b2e5c1da8b5082f7008403c827d045600945e484db044e08b404f806f03160f34070817a87d30b4c3359060879b44cc0018d2d025e0f041d843c9928624c417489328783039420980c285e7038417943b18bce17bc2b380031a6e34ac83490d51a65027e010807904fa08ac00183b1015e027c1798d1a813f00841d8841f015e01e413e822b0006027c1798d26876309f42e1409f80de027c589802100f209f4113822d09b62f241098dcd0762361c057807904fa0bcc11543b1800604bc69642f3804a05ee00e806a825f000c6978d1d1a2a09dc02083d5019a03b66ac8084804317bc2f38021013e475c0c583c91bde36fc44290590b1a159c6f680070aaa05345f8409f813e365c9068148813f48341e44021a1ea000c8ab809f23ae0bcc010812f1a4e37bc442858d01da13bc0018d2706ce477c1c481da825f0b540978d831c2a0afc59c866f20b23842097c2d506ce04bc0bd83b117be0afc10f43b186ce04bc27782f882f70b5417a80ed883a03b2097c2d516562ccc251858d0aae3882010c2f3013e475c2f380030bde159c0108d271bde37b4442805d01c215542c6817b000d00862f3809f0bde159c17991d722ae0b540108d831c2a452415f8b3080430bcc04f91d722ae008487a812f09de104c1d843bf92620bac4a243b9857e36046c6821f0a9d0ec616a83b107722caa1d8c2d505ea0ec41dcc1b9057e36046c28d8d043e155406b916c8763179c2f785670cae2ccc598858d076a382c195cb270a9a0fc41cc8e2485eb000c68c92031a6d04be050812e85e7027c8eb91571b7e370c6bb8dcb057e0b441b390591b9232843378b7e85a3372c68485ef0bce190c6e08567129a2cc45bc8b9d172e0b0616984a5093a19ac2c4858120c1027e8ab80030cae0a04589809f0242365c6ce8d1b1b2235cc6cf805d01c20afc160841f018601d417a82f2858335cc15f81210b1e161c6828643241a366c6d0847316e62ca45b3866d05a20f0204fd1570582027c0308367083e416458982810cae04bc07080c300ea0fcc1958def23be37c444b8d4886570b5441d887505f30afc8f1409f9626008487a8d87241a0fe404f8def1bda37d46bf8df1064e11cc2518b67141a07c41b9808717f9027e9068d8716260b541fc86550a0a0cac8f182f901d6380c708809f11990cae59586a7057e362217cc3f90946478c56480eb057e035c59680a50d5a1ed436081a702a104be0018d191a4e41a409742c196260a0400186571a3e36fc6e18d7700ba038415f82c1083e030c03a885f10a20bd61f983b510810b066bb920d1b82372423984a316cd076e6fa86550a0a37c427b8cae82f72fc40a5899902f601aa050c2d5014216345fc866f0b1502862f385ef0ace19547058e21094602841cf85051b8e386a076c0ed06ce10440ed8def1c22385416a866f243d076e32a850507f200840ed8df51c42385c46380d719fa06ea0edc4a317b2371c44284f70b1a32ba0afc4f717b503b62118425073e03b46f78e111c2a0b54337918e81db03b46fa8e2105aa16342c540ed8bce17bc2b384a317b20284003858d1109028616a8dad17ba1534712409f81ae3832043c0d71be1020e00180d71a5d00ee6e585ef0bce37042b3894d21dd008613882771b7d00462518de68007)) (q (ReplayFast.packedGroup 6 0x163c16b86530bba059c1e9843d098900f65dc8c2905e22d1a010c021000e09dc0c5806f0cb2195418d8087016202f401e8dd51c2a0c2c06a812f1c2206746c19193057e2c945a582d50b66370c8db8294807b021c05e80b10caa1964003831b00420284263819d007a089c094822d0cd209dc0c5806f00ce0c2c06a9193076e0a52033c669094a342c6ee90c900ce30948318b350cd2052c17483c901222d62033c669093a129432181ab232500f632a8659063609dc01e8669093a12940c5806f0c860c2c06a9193076e087c05286b10f261c4c089858d0b12160468482bf00ce2c945a5861523a9044e0c58dcb057e46a201ec03d19464292050c6550cb2001c18d802102aa055c6ee81131bb1021e32a8659000e0c6c0108277031601bc0438dd51c2a0c2c06a80a1025e38440af84ef07f205ea0afcdd501aa01bc32c8d4d02f204a40b280c112b6255c27585b309e21ce2097c0031a5a38540c5806f22b619bc0528c11177a1aac0a587b30d9a06c427b84f51c1a0e7470740a19baa0c2c32a86590636370c16a8bb8810f001c0108087014205540af812e835716242c08b2507d22d2a0afc27701aa0c2c0c5806f02be101c277817b80f203042098227045a091c88390d703fa36c20afc30b031601bc27780790182454c113822d048e1b140fe8db882ab195432c8007063600840aa803b000634dc8348d33061619bc60841558caa196418d81790c860c2c0aa8407022634446a8816512aa25144ad82c112ad05567108d53094605944aa40a18caa196418d8277031601bc0ab8ddd022637642778413083a375c6e980a1064e1554894412fa3d604a603c86590cae43c4113411384ee062c03784a30cde30440d781ab09c202945e98768810f195432c8007063600842f785e70512044c043812900ba04bc03a80db018610742b3815505aa0c2c5dc41559b960c2c87f412f810e458c00380210caa196418d811302f204bc16a8689010e13bc0dc82d504ee062c03783f9083a05543da86ad0142154c702415585aa01bc37081bb043608c46a9412f8cb2195c13082770c86372c6848d45061605940978955121625144ad8957096212942cf82d30cd60af2094c0031a6e347c2c682d50ab5044e13b803d1b76328c0ab8ddd17f22f7c5db866f05d606ec6ec87b50daa41648b08dd2804300841428079045606fc113822d000e09dc0c5806f022637546d781fd0616035407490d68227001c010828521ee195c32c8079050a089c11581bf04ca06cc0178025045a09dc0c5806f000603a408984210186036c0af8d208227195432c831b04ee062c037815502be036c061841500de062c13b81130d5e1e8c36b86550cb20c6c094866909460be46da81fd03e9057e06a915d0616435a0aac0030caa34846ec80db0946030c20a85051bae13dc6068bdb05d232d2010d1a7000e00846e182d51baa196432a831b061608e45d78bbd175a3842010c021082a13bc043412f831601bc6dd8d4502ca032c18581b112ae255436783b715ad027e35880a4810f195432c80070636021c01d86590cae09840bc809f05aa04bc34484a323723542097cd471bb205942518948813f36ec6a28dc902ca0c2c2518954810f000c68f8d2120d20b54344403b809201748664021800e008413b86590caa0c6c01d823901b6062c037808705aa06e408986ad0f6a1b04370821b045a44dc04f816102aa054407591e2822702846eb8e1701aa433a050c3fb01ae029204fc0db00ba196489b87f102ed021e32a85051b7637246e2830b094613dc606403b8caa1964003831b0cae0fcc0bc82390caa141401d82d502be128c4a48bdb03522eba01dc6550a0a36ec6a28dc91b8a0f5418584f7180100860018d1f05aa08e404f4007804202c405e817f000e365c6ce807304ee469c8eb8da31792136c11384071b1e3504116804100760324076403b8006346c1ec83d51b320e4c6cf4007804205fc001806f000e00ec693919105ea0ecc4429185010e36fc5e38bc91b520e3c6fb83890a9608046f880cd1a05021e01d80031a4e001c1c480210076001c6f782f5110a16348c283b32322000c693806f02fe02ac0588657010e029435687b50dc2087411680a10092025c1c183f0814337c46f786590cae35241f9817907aa05944b3403b800e000c2f785e705ea00ec6968e150142360c15f838f0abe384c2a58b9881430bd401d8e15000634b40038021017a02c40ce8e110cde028416a82f31b85028670880031a5a487c212868e80770bd41d980070cb20cac01d8bc909b605e4050838900de000c68c8d371a3a345415f840700820594064893f22760ed449c40a1804202f4058803b045600bc00e8227045a196426d81791792179c19582f5000e01bc0bf85e10bde195432b85f1025e0fcc1c7855f0a7e0e341c1863908c205ec2a780a10cb205e41788113134905ee70d8d531c4a0f54844403b80420cac17a800702f60e2401d82d105aa34046c682bf16690cae17a80070042067419583890006196469b90691a6636b468f84db02f21b4468a432b8042067417a8007076202fc05580b706550ec632a8505000634dc8348d331a5e19bc27b8cb4865717bc2f3806b003e0e3c2af837a85eb469c01042d1815602dc00187ef1a3d00ee32c865707e605e416882d50076028615f8d850142) (ReplayFast.packedGroup 6 0xcd619a83330bf10fb61f681f684bf095412f4739887e129a39ac0e505451cb61ff86828e53017c0cd80c28e4b00bc08847218626199a38fd0ab06191c5e886801b20e50bf618782fc8e2b12c42a14713833e0bf21e0c27f033e0f02388c32306d51c3e0fb870180260db2063c4210e01020620e8154807300e4063808084b3038c839425784b2095c333470d84d6152c84281f68e1711cc0934701850e1712376c32d02a91ba634f80688dcf013483946e18a9a1b6e191836c8daf10440aa425f87de025a12dc25f0cca096a369c7790a5d1b461a985a70bc611a210ec0930232026c06f909283ab0c4417f40818102075410e46cf8e061bda366c04b20e51b262a9864109f51b16078871902551b0637680808d7f448c1b640ed80da03b234dc6450d350326064913a8d7b036421446b387fe20fa358c4c711651abe136886a880b101488c46ad8c8a450a180c64506011aae30190768d4f015c84346a38c9645ea001c00320d11a8602b81e08d3b191485646918c0641c22cbc6470b2d165632385948b27191c2c945918c8e1642257c649095d12ae32484aa894f1924253452d8bfa14b2297c5fd0a5d05460378150810b01b4042421d80e20872040c06d01010ef603983bc877701cc1dd42b98c020ae215bc601056d0aee30082ba88b317fc22c44578bfe115a22ac5ff08a90ad630082b48c4f17ec31346718c8a19c216cc64b05b112b632484ac8953192425442dd8c960b7216dc64b05b518ae2fd862a88a717fc22946738c8a19ca298c5fd0a6114a62fe85288a5717f4295468f8f561e7a344c7ab0ead153e3dd854e8d0f1eec364453d8f4614f2341c7b3238513863d984e08cff1ecc3c7466d8e421c7a335c7210e1d19a639087008ca71c8437446438e421af2320c7730ee118fe3b987628c7b1dcc3a7463b8ee61cfa31cc7990f1517863cc87828bbb1e6439e45c78f321dea29fc7c70a7d16ce3e387868b631c5c3cb458f8e2e1d1a2c5c76b0f2916263b587848b0f1e4c3b445818f261b3a275c7b509d5156e3da87248aaf1f0c32945538f82194a2a7c7b90ca515163df86528a871ef432945418f42177229fc79b0bb9005634880148a7b1a1c00a44eb8d060052270c67f0029136e300918689ab19245b044c58c8a4622252c61f2175088e03c82228943180c320449f8c0641d204dc0750135025e03a8096893b181429f43c780f60f1a1e5c07b079508ae03c822a844b01e4112422780f2089a114c07904511266301863888c7181c231409580ea0252049c075012504ae02f812a88d3181429e44678c0a1512232c6050a81118630285428847181c23443e98c0e11921e9c60708c10f3630384668793180c31d43b98c0618fa1dbc6030c79056603b815882bb01dc0ae4011875e00420c5c07910b905260c581488763000c8aa437b800634da195c0031a650c760018d30862f000c69742fb800634b217cc0031a550bd60018d2885e7000c69042d78006347a169c0031a390b460018d188583000c68b42bd80063452148c0031a350a260018d268473000c69a421f8b4e199a10dc5130675076e02f87f083771e6437341ab827e3f3a0bdc5ab04b9059e13680d506160a420afc0ad0b89055e2d583f082ab01841bd41538ed61c52077c277031646a407790d8824309dc0c582d521b20bec077c6d70f461c42043c31d0cbe0c5a008c007217a0042033c0ef02410046003827f060e02fc00881eb0b8601cc0bf819b033e2f2426d822d00ce055c10c80870f11019e00180671a31021e003827f060e067c36c81528023055400880070db22dec0948a15010e055c0f88cbc82af17bc2f3855f071e159a008c1550242001c13f8010810f001c13f8087060d055600386d904fe0c1c05f8dbd0b1a170c10c4011860e067c36c801082a700446ca40ef8f122fdc0a5899e80d71c5c39d40678006346c8348d1d1a2a03ac0208165019202040a986a10f661afa003c00700ce01ac09440678caa1964033831b058901ae0aa811300ba196403590cd015603ba0aac0f30e3242fa097c03106c904a60018d2480cf001c03380030252349a033c00700ce04a68478113809601dc32c8c9281df05f487240a583ae417a043c0bf1b0d019e0a3812122fe01dc0018d2d1a3209dc0398185057e019c69b84070b1a347c8c18bc909b609f4115822d1a3a345401780c9008203b485f83b503322dfc3378d3280cf01cc0018281162634bc04183fb014a1abc3d186d700ce07ec0d981b90456347a033c281220500f620284071c410086026908e800f00840038d971b26196432a831b061600f46cb40218042001c6f7806f0302019c8c280871b9e035413588850caa196418d80ef00f2044c113822b045a06fc3858a5a822702f48f540ef81aa09ac05286ad0f6a1b846df81b90b1a08744728a2c810f37bc0018d271bea128c043839f110a17bc2f3855f0f11021e6fa86551be214140774067810e019a050c2850b8d021e21091a509dd019e0c0806f1bea101403391ff1b9e035413580a50d5e1e8c36b8dbf0006349c20a8dcf04d616f42a3911d040a0e7c6fb4067830201bc6e780d504d637d420280a50d621e4c3b486ab0f661d9c25185ad0caa34343218df10a0a076c27b8bdb196a137c30a86730f8a1f243e387bb0f6e1c343ce806705b20aa458240678b0e))) (q (q (ReplayFast.packedGroup 6 0x328e7408f7b02663cba3b6c0b7017613b4657805f196a1db46518859143222da3b6c0b7017613b46578cb500ba017c65e8e551f1a081c31a80b7017613b4657849308f21ff43ff87fb0eda1fce3f98bdd89722f7265ec635016e02ec2768caf196a124c23c805d0046005c65e876d022e0494721889b0212207a65ec1330046005c6008117040e3d2a65ac0bb017201842a385c5196a40cc2a59034996b15342aa9044995f18dc1cd900e9003400c2aa901a8edb01844298843109221a442c84b90c2a159427d85ad10021db2651c0bb0172018430f85c30ac9328603090028f9f0bac34e830d0cda1f3a649c1fd1ce9217e171885e99131be415b48b1916231360d78888984b3c941038e36982311d484d8452981b081c7304c018ffa04943fb4bfd840607fc7cd4bf98b52119a5f8c1ff1d1d2f8e03085110ac52f7e1018fd697bb10f45ed909b212d2f6e08487c697b309ac6814bd3a1fa07da2fbc5f50bee07225e7c1b5178f09e40fb4bbd87a6045a374c6e90e892ee600f8027005a00cc82683e88e6f0eec1a187270e6d2ede12282a082bf02bc0af40eb831203ac0934baf867217e25d6c27103f52e5e1b1805708c12686171881b934205e23b0c60f0c222dba31cc6390ec1147e2fe86f70cd214fc3d8851f0c491f763ee8105021225ca3eec927020e2baa3eac81b0faa04243ee481b820e041440d4b7f9e323c6c2388f0096f71e9c3bb852896f319ec84046d787521b5c1d64b6189261c225acc5d905712d462868528969717342e789b4967b086414385be9673182c3124b338cca05e40bb8051012d2a262888a8887cb169403f85450bba0f92595c2e30b560244130412f803604ba46ec43b20c12076300881c900f219440381f111b92c9e30f8b258cf20f221f6c3ed00d12b5e3a4875308e92b26260810713c52a262bc8468945708dc76b4a19824a3dea509c4310a0d15062a0863d08a522be25f8782913f076426d423d851608f2438cf1102ca3a8a437c2b710ab19a43d890a29097123c1e948478a5620ee2e386fc905f0a9c08282b6904f0a9c15b482382ca3a72180c5fb05e20c0240ec6fb09b520563d386f909b51fd6286852a81630b2c05887e785c226223f2c3b5094d1f6624487d3887e1152058c6790fca02c43e987d9020a20523ecc679020a1fd40f884a5105d1f4e3ec87d3094a07c43f340b18052006408880b100f201dc40e87d90fb61f5c15682b70dee1c0c3f182ad104d207640e802900320444058807500ee21c4411881d8fca00a400c8111014e41cc058807500ee22bc09c81a7026e21542488e408fcb20743f2883b0fb2205442382a9056e1bfc31e84c113c6212a40ec86f020e041440e486f8fae04243ef47e590de284c26084b30fc921be0148019022202c403c807710de207415682b70dee1c0c44f88278c3a049441382c2942700a400c8111014e41cc058807900ee284c3ed87d7055a0adc37b86ff0e0618f450c8e31024a1f8a50cc2ad026e050c41382c30b9a1152509c02900320444058882300ea01dc438c8af024a21c2411c0290032044441148af9dfe059474c482381620ab403c807710460adc37b88af057e209e78182d51dfd208e03b88271046052c0928efe915f0ab4381915105b6052c4578a0d8c3a42824f1c43d08fe11524f0c4c10c3a049423f810708ea426c22a49bd8976150a4dac455133b0adc4ccc6690ea1262603a807702f102c605880290255255e00c802b03cd25563c78592929b192c2a747078e0e1f2a34cc6990585071e33481c68d331a643d849498d9e0b0a4a2c3b5201524fe05980a705411e763ce8542838f1ec4313405580aa025a0e2c1c5038e17e249ec07104d2467249cc4ed126302ac21c490b81ca10e2472c407064e15541b948e18aaa0dc2466c2410f0d231e8ba87a49173417431348b38a1a14ba44bc3d507a23a9a035ceaf02763a6200ac06b0029221616283b690fb015c08b43bd8b1a0ef20a8c18901d6054243cc0790506030a1f7c3ef087121d623085a70b52026a439c40b0a920db2181c19706050a9606e8096853f0a94056829e90d70bc482790572151217e048817c90bb2c84428c9c70ae22c523f8c7f1063d2106210906c907f1d24400d0550ce11fc61e085068fdf142c29547c7887a11ec22a411b8cf2199a08ac11b003604523e2c35108451f0e2fa84688f8310842e247bf81be025a3dec4990bd212723ddc59b0f091ee63a587770a52175c22944af89ae12ba16ec2e905b91ede1ab84228f6b19ec27f47b3854e0bac16147ab86ba11823cfc47d0f3e11523d1c3571fc11e8628a80348957132c255479f8c7a1ebc851479d8e9a11523cdc60b21450c0e14183028e87156c3a147998f4e428a10fc605043d1e5e28a8513006912b625984ac8f2b042c0b7479388fa1e0a3c7c6390a891e2e2ab85c921451e265c786248f0f06fc112478580e601c43b94783971e428a3bdc4d50ebe1ea485147738a1a1652256c43f09591dc6141914e84431cc48938911044244c23b5c073080e1a0a3b4c01b03c11d9e33283f08e5f138c215832f07ed13668a3872a880b0db426c806885ef11cc202872f024d054e136830b233a054c17b45c1882a17023b1c5ab07e91d5e2a485b68e9f09fc1504747819a010c1ed80848e7f02ac150473d882613b239dc03b02e9) (ReplayFast.packedGroup 6 0x360e8518d278f4e1be43a58d269b03176c22a49b588f226d269ac6451a6935fe3d38626916315dc4584d7d8dee0ad26bac5af19b135ce2d78c749ae3132c2668c589adb16bc58d45658aca1e9a6b5c43f095a427c2294d6981b227ba6b3c50d014b15c4052479f887a1e7a6afc01f03cd177e2ef86668237180c08d4d5d918e428a6acc50f0b5e165a6abc2e917a9354e2bd855e9aa310c46a7c49509fd1e7e085879e9a970d4c230479f8c1e1e7a1aac35507ed1fee3fd904e9a931d4433488269a8f0d846a0c1df08c134fe7938f330cde3cba69bc7a9157134d62a787a71571233e2a688ce9a671e9c3124d3193320aea697c39b070a1582696c59b18e134ae7a084f71e8934a658d85af1645349e22a85db056d1b2e3d486ca9a4b191430587829a432e3c3154d1d89f2347427a902e9a3f182c3088abc963f19143238b1e9a3b114427a8f429a2f12043c14d07962a166c58e43e589860f92435c61710d50876028821c8d2710243494b7b8ad62dea5edc0d9052d24e6209893885ef064417b475788161d5a386c2050e19278625c8bda8fb312cc3ec43ef81be0fba470c40b11c122ce21e89e0895f110c25744ab896212aa359c0d70d651abe06a86ae82b306640ac48058b3622ca3e3c2eb0d391e3e25c87c684bf037c12f471781c21c5a348c6770d2108fe03780731b3a422c6cd80711b22481c6d185ef0bce08fa0aec15d0062439405f842b032e001a013c0b700ba018417c80bb004e13bc19547858aaa07322eec65d0bb906ee47181bb106508fe2aa856711b506ee30087850c8e1664406854500da01c40dd823f03a220123c2c6470b3216a446b878f0f09330e08082ba8bbb123c27f43e18a8a17741f04caf8212278a650c65d07a617ac1db4c118c2a19c2600c02f0036079a5e9c32306dd028620d80a0839b07345e94bad83722eb25f1c057023123d625988f492c3245467385a1189d24562ce859b188d23d626084bf12c123ce27c842c8a33146401a48cf8c16431c33847438406233a395c0470a4e0d122dfc5bf0e5624240eb89148e5707440e989268b7f23cc48081d911e916f62de80c10b7d156e1ed8043019a0ff419187430e221cac893855b0e8a0d0c24484268e870f6c02180cd08fe120c1a18743084d1a4e037846d031a1a4c38846a586460ff41ed80430e8e03b43528123224e0daa5e3c5a10a512dee306850b16f6189a583c555178d24f6259843f08a520a63389057214513f60da882889cf13f427346e5968a1b9449e48d982da058c76448cf83fe3e7245bc469115717d41e64027898e02ec05b805f00ba009c01182d1085642fc2398003115522c62888468914b1eb43154721862a1c82446c2172091218633482ba90ab183c85148538c4e1c7415b484384e24472414c1fd17b1200e0e388268023004417d47d389661f4a3ffc85523291fee3d386f9104d1fe6286859b0a551fde288849c819301bc06445658df20aea2b0c5650bd215823f9c1831d311f560b681631d891f4630586708edb16ac04883f687770c9c1dd44058f4e0a7637c82b48173075c26d40a98152389c0b28e32815305b40b18e28804b0094054857b10c202e43fc81f1111902e60d78852815302a409b80b8839b004c0028404817302a4012882900be008c00b813d0926045c7868207195d02a601280a9105202e402f805d0046005c3b68e570926045c6578e31040a08043ea8e4d1c920a7412781cd02f91db60128861024a22c231ac05f00ba330a0f7c4b10d350096012857b11b2200a012c829092619e4030805d0eda10941d3833d114a1f4431a87f303de08143e882010046005c08b806100ba00943fb87fb1c6e38f471a830f0a9a079c71d8be3057e21623fdc1310fef008c00b811700be01740128e311c9a39243ea8313160d07be02f805d03de395a3f9c023002e045c02f820703de04f478647d18ffe1fdc3fe87f30ff507be0118017022e018402e81ef1e7604cc74641ef9802008c00b811700ba00940f78be303ce1f440988e448fa304cc0ff8f1e83df0ff46008023002e045c02e8d0b1a3a0494091811f0fa2210c42c810903de07b41b48e4501a601946f448a5905211e41e486090c3e341c65088a50a9a4062452c859114a233c45b84b9087a04946084d098b52199a414c76d084a018402e83ab0afa200c6848829002e00940f381ff1a2d343e08484589a1320a402e8d071d21235621e84529053200c414876d084a018402e88d5075618cc68048d58cf2343c24c48298eda1094030805d002e009441483ab11aa15f40f38d08905320a4241881e91ab1094030805d075615f446a4d0983ae02a405c82a300be01746848e5b02763d42684c06100be01741018e491a12397a46cc86103e2236268ec81103e220b268dc1fd03fe39c268cc83b0569345e02f805d1a2b3d6409b8e629a1f15ec6878d0a8edb341c3b6805f002e009445e8d0d1a2a3e2c600820703fe410c7df857d03cd34563b688bd02863432689c61f1a2315ec24c4d0f8906214e42988cf03e21ffa686c06100be01747488e5508e23a2a685c8b7109207c43fe4d0988e222f2683c0bb016e13b2680cd010286340402f8d05826e3de2680c05f00ba33f673f81391c9d330e65e8e3900be0174660c1311c9d32f609b813d1e0932d60fd86b9024d32be3ff81af0ff1)) (q (ReplayFast.packedGroup 6 0x2eee10282071ce5277e17582f113bd20a6305882896932eec1788b4898b735c462d50899f5207fc73f50879d06080c7ee5085a09a00d4086846298cf3fb41858fd898b7316c26b8c669cdb2ff47364bab80b2045a59dcbab05e22cea59bc2eb05d22cda07ac0f501ee17e270cc60b1c31327610282071cd9205640a8ab8915f189c55c8c9c8fa317ec23e88ae8f971f2c3e8472fa10a1cba6fbc1d91bed421623e8c84a10310741d55079891641e2397c48518b10fce1f9872f078626ba83ec571137141de2459076a0f312146305077890a318a344c61d08860ed425a84d720ba1a242535075875636e4839507186a210c438484450a0e19741f889af0a0138260ec8e088b2b084c1d785948b2314342c848838836220a82ec4d720b9362621f8d88a0d704947bc506998d612d4619505d888642524d6c1d91359221633b8495110938de55381d91641386630a861716e1344630f8677092a3442509c677092a284a692c5fb1c2234945ca4e15854e38547084d178bf6345a70ac47908c6040471d4e079c0e14aa28cc5170a31147e308851e9bd70cf470c4d5d86960f323acc615024a1f1c3ac847489ab38dc26a47d98a1a166c3ec4d198c163572452c8a50a55201668c880495470cf421147558b361d523bdc4810ef51f662b88dea8d1f0a9c30b868e8e9b1d343ec49d18b46166c55148a58b8e2292372c57113a115060dc826984d21b9228fc5fd054e14fc2a0851f0f4a0ad429386248f3318443cc47f5828e38523aac62520ba1fd2254c4a90ded161e15b875508e9137e0ff8144813f027c2c384dea0c732c42598c6e910701ec4414d759aea33826c8c2a71b2141662648ca69c1b38342cf859b1535415e3e390a7175d411e2868592a07b12c465c483b83ae20ea792c4b91e4920ee5d7883b0fe92a2e3248647151540d60ec8f899a321fd231cc6390b210cd619a81549e7f3e2479f50339b0e14c27c4c1311f112676084899ca05f05dc0bc8051022d2b5e21e8ad68ef7183c3bd502981fa04b2813c689208d3f8620c84e29f9f103c27144a98eb612a27c6c4430992425a7a1cb7d151a0a9c70d8a169e4b12c46354dcd82123732338c54f0f9219c278cc419078d3c46323854e8fb304243ec4f03854e38ea77fc1b70a7a1b8c5a24ed78cba119a6f1c48b1bc53b2628884648f27183c3c94b538c8e3842526ca4d0b4a16745294a4d96a6167c526476f8ede428a663c43f20b51e0e3238cc68b9f1e2c33482b50baa173c3c14e8fa07a13dc8214e8d899a2f7273ac60b193939c626684cb19092c2e1e9865d0f852c0e7388b0b09922c0a738c4cd09962bd2730c48d161d395e4e3856f163534862fd8d209cab120c5424e4389ea13e48144e3da04e13dc8154e3b8c0241f271bc14702ed3316324864719891e2e3d8878a9b4f369c1fa4e338c1e18445b44aa999f6167c5544c4f989e16742cf8a709c5333e42cf8aa698a331442ce859f14e5314655185a518a138862cf8a549b2f10ec2ed8d9688b717ac22d84989c37074415a4c1189ae304270cc43b07a536162d38d849c2f04044374d979b2e0f326d4c4431b51331e3228649198d385608081769c2707445d74e118c2236ea1f0c07f07c1313e62785a515411d5637c87549c1f0cbc1e546898d121d7a706cce70b462a82704cab9053b417c3d385d90539381e2e78d188acb15943154e058886129a4d9c1d903ae26ca701c1d903ae26ea700c4d70996323a6ffc2a710dd37f62fd8782993b18343078c9c8f1317ec3c44dfba0ba18926fcc101104d286e0e88a1a9bef211c15d4df5898623fa570cdf515c2130c4924df5897612f448e4ded80ae0f326e3c6010a9d25c66e384b1096e25c26e3cc67097a25ba34ac6950c4d22e62cd88b916a11a2e6e3868b1bd937c62d1854e9ad712cc6b549ab83b2075c4d54def898237ba6b5c3411ad536c66d88624987b12cc25f8c3c9bcb19a46f24def896612e44c24ded8b5e184c3384799854e46c43cc47b986821ee26f5c1d320bd37962e782b49bc704246c14a0783a2281a6f0c99d08b1362e26686708f430a9c30d853e86c3119c24e83610f4126b60eb89ac98db362c6364ddd90760aea6edcd490f1d37560ec8405880a413a6e7c63d195d37364ce8cae975f0a9c15a4337866e2eba430c8610aad372e23e84871915371e28785af0b2118ee33482b887c7154c31d83e2985b121c4b1c10b1b0525764b18c2d12ba12ec4b84c2d897a130c6164963897e12e426089629b8b1df43bf86690c7a146c15c4d839696360a6e0c4870c8e17fc3c1451b8bb6115a19cc3390a351c7638e86249b7f075c3f74dbd8dfe19a431e85570ba6115a6ddc6010f0536e61d1804f075536d621f8d7e9b671de42954405854e101207fc33701fe41fc21543e787ce103c1e98445085536c63d3875d208d36b68ca82b7054e2cba6d4c4d7094d369e215840f07ed0c1605f83049b470b7c08d4da18bf617f458b4d9f91da367646884cd1179345e3078d169b3700bc018822b018210aa69bc0bd017e34da6ccc031003e045a6cbc101056d365615382b89b23042415b4d8d8c0619dc3334d8b89023172314c1090c511dce2cd8772945f15c451746738c2e0bac3394d7f8c8e143c30691b11afd362621e8c849b0f18f43be4d37845600cc21547cb9a6e1f2a6c2c3531511) (q (ReplayFast.packedGroup 6 0x17662ec82b49c2f074c51e4d578b46355a704d0e90e45381e178869c92f325e4084892c8ffb1ff466a4df98ae232526cfc1d7102936762608e3a9b07181c8334d5783b20a7204dc0510135227e84c889e9aab075c14e4d198b521272686c35d07a5324e6868c931ccd343610181ff1f41342e33281789a0b182c2d18e0899fb183c264909094bb01248554a3980a61efa4d4ca5d1472075c4d44c8980b20f4a16cc2f1055a0b62626c4430fc92ed6210914a9687169c233458182da160258bcc21176a0bc45a1478588161e12528c18501ae1ad251bc285045528a65148fad03fa3f72514c201040a3e6a50cc5ff0982153a4f0c677092212624e4cc0b1aae329a4ddc9bb1d51059675781651e2926ee0b28f128d7f3a9c754840b036a0c8c35f458182c63b0a2b5c56b0b0228c24ccca27139207644dd46f183a2074c58b456b8de215ac512499193222ad40e88a509323075c0e98a368ad715ac51446f18ade15c4672458199da15b467a41b18362160437848f199fa050c68243ef91e2050c1f748f19cc604e472448ed81ea0442473c2e102f108960e2822491bf04e471848d19e9611cc79d48cf82ba0a42465c8cb028604e472348cb9cb204dc7a648c39486465453148c1833a455a45ec48f0a0d22a60988ea291370e4c28348938cee141a448ce431c79222649d88ff03e22642434c04b022d219e20b833102a9216e110836d10b300340098d0290af0a04910906c90ab167c2db484d881a100427d48498212322241ec48b098237f214ec29d0b96381a14ec29d0c4d20de08584c11b051a5e34b88548f3318043cc442987f610a2418c05b03d1207e0808462902f3d8c1198ebc8ffb2f941788b808fc341341e9478f88fa433c3cd46cf8c2e1b3a395c5550a964012385ca2d0e0f16744ff469d8c2e1c1c34e463587a21caa2a8c4090e2111d60c8870a87df04dc7ac40a5a32a01864cc878e804b0094418402786ae16a4544402588ea18d401288bd004e31e40124027817602dc276805f004e04946cf8f7a804f11e446880bb016e13b4434860f00c2133441490030b5a233c42c85670a22142442d88570b3602944ed40258c6a154446080250046005c2498116804b1544460881f0c6a00940848493113500962a888c108ea23446268025164a15ec68540258aa223043fe82c5004a234401380bb00ba13dc0d381371c7e1f84170811b07de05f23fec551118218d402f8f050c6e43443fe455191a2154486a88368aa3205c31a847511a2018402f8601107a18741538125109200942668493115210f408489e11e0a355478387490c6e14fc28485510ac6237a424c83d024a02ec05b84ed11a2017c47882cb1ef520f643388d11092009240bc63511a2008c00b8117102e124c4784817804a239a408c6150e0e131231ac8ed017602dc2768d9d117a343402f8635026e3e2a23ac4751b3e009223ac4751bf211d446086358906234223ac4750c6a20444688891004a224c26688888c6b11d440888170c46182441e82c9054e385c31a4811835e2342404cf7b0ef704dc74046c79fe615547f5447591a220246cf84751186232c22190530f4a1d4c84b886888eb3a2c05d80b709da367c40888d1101222f431183090c12414c68c88290f4a09ec3a986c720ba11d2363c05f1432213223ad053034e1e943a987a70df2110c3bd8475023e04c48ca86c69d1720246fcc48d11a128661658a189073042c41343e99bf20fa216dc2a905b520b62468f789023234440f80bb016e018402f805d09da20e426688111f0e04dc745481191a2207c41c84cd017602dc276880909020184467882d102215a42b085ad105120464088623118e0b2c86c48cf8aaa233a86cc05f057e3dea86ac025099a20e2404c8d111ce009430f8849117a133446f81f1101123c647884cd1181212642484cd10d11de63bc8bc6a1a71be432582a91b2e14fa73dc5551cf5434602f805d1e1a081c71850cf8f4e1d2c46a50cd8b5222ac2304bdb84de2f6a864c0910ec516462cd8590a08f166c8234def8cf614124b8cdef12e1351e2d58d4696a3166c5a847ab8b4e1eaa84ac5a9212936863008da09c17382c10c908b000d054e0c281528d7f155435f8b069be317f46f850c785360a6406150bb896a150a4ceccaf05522672859c48f0a053de6082886e967333e42ce8c5282673cb473f81331ef1231e4638b38a15b132c34e43f580ea01ec1fa50ab81b6025a853c513069e11a2852c2e102f942862ce909f8976345a84dc447217d425628a81dd093930ae0be817901e621f24fcc9f918553ffe05f84e3000d395626686c89983131c2814a959caa2a5265eccbd198238e2739c2a91ce53f261a78445079919be3378fa49f2f197c0be4a2b9f9228ac7cb4fe99fd23fec3378ffe94930bac1748a489ce70ba416d4e6d84fa089a3b4c02f0ed10cbe013817902fa01dc64380f322360164003832f006939061e58513065e11826b8cd711c8204dc7854d71826204f47294cb3850608aa643c033005e42fc54380bf17ff10ac0034b499c02321c2668cb2966f39fc1018fd88f67185c3d949f997fe0b9c5d449e79fda404c33790168d9f2ebc36787b28d33182c34c879a93bf2cdc5a449dd93ba279c17389f8939b277c8d789cc97fb35c45fe8e5c9b6b17ec6da4d7f8bf635fa6b8c1fd1cd9) (ReplayFast.packedGroup 6 0x3a622bac54d0ae91af60ce8e988d5b033c1cf8e26819f033c759839b00d5033e06786bd040e05fc3568ea90a9a216c386c2771d4a066c2db46f5838a08aa35ec6931d62102475486ad870a01aa051c0a30a9a10240fc8eb1033a067c74c869b857e3a92349c19d0b6d15ce4338eaa83473abc0358e2702723a640ca8e9b00de05d40559073009a3a74027817f04ee06d42b98eb31d1608043498d030346240476489028d2701ac71380ab1d5e41cc09c8e99032a3a6c13b85731d66007c05f85470a9a055475445738286389c1cc8ea7071e0e7c7548ead01ae1a4a000c00100d7050c757400180d6000475981371d320e2c75480cf02fe066c752827b032a3a6c0379131224e1a6c1ca857306d91a6e2aa838b1d5100060a180011d5d01ae206869b1d620674035400180021a6e20584011d520e147564001840e09e40bf80cf000119fe12082a0801f0e34757400b831e0afc00491310d6e457c00781fa801300240058cb48b77099c13f8ea503720afc075c1fb0d7203aa2dbc1371d3116ce09b8e26818f031c75a43e388e60f8a2d8c4011d59162e1c681391d5d162602e80e101850a5e0c2826d0d0509ce0388273226106360c8818d052d15ce1918ea689bb0e84757442d81b210b2269c3a11d650bb603890dc852f299474c40d181aa0e7c7598279081615541f684dd0f2216ec37780e300ba0a2c42d829702fe0bb475284d31d62104c43c80d087db08141018eb31c4e00341cf8eac801b155420580d905263acc1f68e2707423abc4798745224e0db4267800c89bb1554205912722be0db40098b0687db036413c82030f0903467508e9f04e20fb471380d10f090fb67508e9f04e206e42aa81f722be1bbc1cf8eb307da1abc75243ed899e15341028071081603541f644d384d608142a5857303ee1b742c78733081a15242dd84d309ba10b41b88ead0aeb0e247544573836606e46598e9e8a93152c10283ed00e2002c74f870d050608b411343ed84d6340c52d81b3037208b41118e9e8003152c47f800100160fb2267c17f0306060474c80f981f23a6a1f1c12b1d310036006826f01b20ff435a89ef0b1e16c421683e30aaa16da1f1c4bb064e0c8c69c8d3b0b3a0f8a149c67f052608145ed4293840a19fc2a4826f01b20ff469c8d3b0526133c1b68731224e16242c587450ae615d43ab85bb10aa1af421684bb1be2430c3e485b30f7644c417684d32169133e13780d90cfe0a4c2a483fd001a133c1b88731224e16242c58745226215d42dd88550d7a10b417684d309761ab2267c00d04de036433f82930a920ff469c86f50e8a1e4489886bd085a16ec42a84bb099e1854176869a8deb004c137854922be07da33fc54904de03641fe86ef0dd61bd4893867f0b1e21cc1b885bb0d7a10b41908327099a0f3c7558f191d6129968bf8e9a8e2f1c5c7598a518402008474e4717871e3aa41cc8ea700e209e42aa840b06461c5c752839f06da294475641b18aaa0c8c205837282cf059c1858185036121c62458c6c8b0316044384a59962e2fd41738b9c94972e5460e82e717dd29265248b4105e22eca524c2eb05d22cba51ecb1705d60ba459849f993f2292c52c82f114d927e65248a5705ce29924efc9df13f127068278b9492eb2cfc1788bb0921f243c119822f1d75243e75b82311ea124264ba890f021224224bac105020e28f2374c6e91e7a0f6475646e987b60f4475540d381a61ba421448f387fa23ca497c05b06c9046602881189253016408c442987a210a247fc279040e0ca247cc8f91f5a07fc74148f9840e080472e48d992ea042449448bf917e081c1028e2a917f3b841018e2e916b327484348a38212041c497488b85d20bac5964887910e06bc0d388f8910f27c40d288fe9103309410282031c8921966498205192621941038e5a90ef2d945e682e7180d21b64e089ab13e521961008c92906b0b8408a451b8216146c71d482b86fa11a240cc52120c11f4630787d0900f072c43047eb8976191c68b47e3897e36ea3efc43d08fa11523edc10b1b3900b6016883480ef169c03b47c3a09e4274824416591b2059231cc3570f86212a03bc35d07e900b601687db0fbe01d403b810102ea18e23efc02d0fbe19a43d8904f10c91f7e8ca88808fb7121445f4639820a1faa05ac48f0f6d02ce1da859d0c72129a016c8eb100e02d401680b302a91f5e03a80790cba197c13140b38ad202cc0588b268167187c01480190fae1294249865f0166262408884630bea354a3ebcebd00ea00a400c8077022e05d44b887d71032222c443899d10d91f5e03a8077003200a408b81750fae1f6c0d488771146267445a47db8fc61f7c4ce87da8faf01d403b8175105606a43eb40b3816a02cc2e14ebd900e02d401688eb1a2205524ddc5ab20cd252630e81251291208e4118f0e900f15a475e88068fab1f544dd4ebd816a02cc2e185609d173a742938ea69d030bc434d4a518e6629421b0c5a706c1399e24987c49cb3169c23448ab86ba22ac3d54e478c8e1674261854e9077166c41d4dfb9bf62d426aac5711aa9390e5b08351088a369a6a0c5a906c6350271fc0dd012938f628a81dd0f5538c62d4835d01221db486483e71b4e0e6c8534e1780420c7a520c5a10539286e70b8aea838f18440e38bae938b271458681d3148126ce4d98a1b151d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac43598ea904ee3a64073809d01ae03547568ea100d20a0413e81271d6a3a7c35d8555001d004e00282771d32099c0738287050a3a9474f818f057e064a002c0091d621acc75482771d3200042388eaf000a035c0148ead0182139a002c2771d32060c3598ea9000a3a94009827f05060a1c7508e9f1d6a01c40dc855507da2f62009c19104ee3a6475180051d4a1acc75484711d5e0024758800100ca004c06382fd1d4106265a2822d053d031e10182050311004e0098e9b04ce00bc1768d031d3e06d411183031d3a2f24116830921ae3a82032c5470aaa031a002c6b31d5209dc74c84711d5e099c15f819b1d6a0ca48988cb7224e1a7c8af82f70a9a0da47598065000a0882032c6b31d52039c0f684eb00ca1ab217bc2672262457c89386b30b6e3aa2110c3a11c4d066e3598ea904ce15540c89131224e457c2db419180123ac40188073135e3aaa014c0230052000406280d70186104c756400984ee3a6400482bf08ea3a92004c2211d421acc754819b1d6a15541b982771d320644239826701ce0bdc00486b688eb088475086b31d52066c75a855506e6000435c43738d663aa413b8e9901ce09f413f8e9f1d4a0afc349847483370ca41108ea1050215cc13b8e9903221acc754847304ce039c35b813711520afc713819b1d49088613b8e9903221acc754826701aa07d471382211d6a0ca435a81390e660dbe1b78eae865300bc0388a371d3d088606a82771d3206443598ea908e6099c2aa83ed02a7088442c83728027054c75280131d4216c4194418989a6389a0a9c0131d4209dc74c82bf02a5004e0098eb504ee3a640148001050215cc34180131d6a09dc74c818900de1acc754826707f2106c21086b51d563ac4399832708e60daa0a9c5b101aa00bc2d9815304563a7a2d9c6b31d5209dc74c8023005200041fc83fd01863ab407185b28b6303540098eb504ee3a643598ea90062030414382851d4a3a7c15f815301d7100c2158eaa802709dc74c81890d663aa413385550816004c0758ea101aa18d434d8e27057e16c475240eb802603043598ea90aaa09dc74c800104fa09fc74f8ea5037216ec15f80eb08e21a6c7588eaf01ae139c75640138d663aa42aa82771d32000400980d505ee3a8415f8ea50d730bf475140138d663aa4205855504ee3a640c4806f04ce467435a89110e661a6c35c8ea107da2c1c009812506e51ae613b8e990d363a8c15f8ea50d663aa4205818904ce01bc35a87330aaa00c418782a30e6a02bc756842b243a3aaa34dc6b31d52102c13b8e990312099c03786b50e66467448885550b6f1c040fd42f78d663aa413b8e9901ce008c0148001018a035c0618ead0826103c75882f71d55054e03782d502a516c613f82831d423a7c06a820305d9162e13b858b1d310f061c485b083eb09dc2db406984ee3a64011802907821a6a002c069000a07d2359c2771d32162c2d946938d722eb2341c5890b6518d600680d11d5915d60008205040e3a842c48e268ae7008c0148001018a035c06184151d5909de000915684cf09dc75282670653000418340eb84f211cc2aa80ea84e7100413d9130839b3aa42aa8ea906460ff41b691270e8a1aca0d1cea71d520c8c1fe807b01ae000420c81cd1d6a068c02e80e10b1232b413f8e9f1d4a15540c291bd04e507360008419050216240d1ce27026e230474c419b850e033e0708dde81470a048b8406b8002099c13785891d41003e4888bac8003028c756806b07fe3ac400086931c4d00060008ea9001e028c756806b07fe3ac40ce857480d701ac71381a31d4a066c0678e98834701ac71380011d52033c74c838d033a068c75840cf8002162c754406b80d601bc74d81950b6d01ae0518ead01ae033c0bf806b1d66081c386832880d70004754838b00d5033e2a380011d52028c75681cd1c4e0e3c1c1838d1d663a9c75784f9019e0004754886701463ab40bf80bd1d561ba419284270e8a1d0439386830c6a09c41358e9d1d3e233475041cd8e1a151c03580011d5205fc1c5837f1d663a9c103803f2342033e03985728003028c756817f017e02f41fe80cf1d32066c0ca819d1d4a3a6c758827700de035c89891270dc2389c35e846d1d5e000475a91a3039a0db410383231d660e5475340018dc2000471346bd819e3a640cd8ea504ee05fc0ca8e9b00de028c75680d707fa44c489380bf017a1af2370c0a31d5a0ff40678e99032a3a6c037817f01ae066c75282772262449c0ce8eb1017e02f41b78eaf08da1af61b888e10a8e171475a40cf81463ab41fe817f02723abc06b80cf08e63ac40cf81991d4a3a6c13b806f2262449c09b86ad9c4e0dbe1d083971d661b8475340cf81463ab406b83fd02fe0dbc75281971d3601bc06786ad2262449c1b846ad817e09e41388eb523fa3a7a067c1371c4e04e40678eae86df028c75683fd01ae04dc71381391d5e09dc00580cf8a9a134a051c0cf1c4e1ab475980a31d42294435e8eaf06de15d609c8e9886df028c75080cf1c4e0dbc3568eb3033600847528e9d04ee06d42ba81f68d7b033c1ce8e2686df1b7439986ad1d66033c713839d07120e4c7578ea91d4e15345e9846d08e21af475840a38d5a3acc0678e2702fe081413580d5073a0e241c98eaf1d523a9c2a6832310b6028c20486dd1d621ccc0ce836f08e2) (ReplayFast.packedGroup 6 0x66420c90bf006210aa374c0910b56369a370c9d1153a167c67446dd888e0442296c56d0a591b6e68685f50f551b561cf83f68d83184442946bf8e3a465235ec5790fed1aee63b859d18651ae67d481fd1fb11ade4ac810515b11ad62ce8ae28d67228c4bd810515e51abe5fb859d17851ab65e185a117d51a7e3b088528d370e1c41544a9829612a48ca43bf877e15ce2b9895b05e224ca34cc979020e041457846938976130c4c9457385d20b9c4a140ed8552075c2b940cb819603b2347c39d07ed1a165e5894f02162b2a341cb910b362e7a33fc08f022118d64cb8b1518e2258c67646099492292a2e8c0fb2219131617884c48b9f386430e8ba88b9b2d2466643e38b420f8a2ddc6151b1516de25a8c4c8b6715c46cf45b1891e41c227fc64509fd100e26087948777100c1dd45a38cf6140a2c7c3fd0e21154623685508b1719dc6a845898bce17bc2de8563083e422c8a580068aeb17fc3c945738b363e222a4c6010b9d15162fd878a8a5717fc6de432f8cb20cba28cc61520b914062cf903489ff180434744eb898230b2274c057215d139e283865d07e1137606586c089a7124433b84fe899f043c086851888eb169c218835307e1114e27d84a7084a0ebc1f8442d85ce1052214c4cd1d01106e092841a88430eb437683aa88370bc41568810882b0ab450640fd81e203f423143ed8cf60b843f880ee87d716ac6c143e3897e1ee21e0c5fb1a69048e19e8a88823f048c08f8de8877b18146844377890a41aa1b9ccf50b5e33e20c2c187030a231a1b8c1d103a62c521b7c48b18c90db603886848447088c4878eb886d337743f74331820a3c0a194c5ff0f390bf630882f78bf6325a142c1d705090bb632582ad23610a1630085450aae171c33482848527168c0ec87770df20a162ec852a8507042453a4277891e045a139c1050212254a133c353168500262038008844701f44878f4f046e3d82110c07d046228aa0fdc8d9020e041457641f9817e24c20fbc4690a26369a0facb4919c507b6243878883cb00bc00d81e4839b1e5c23241b18eee1be45ac852a8347068c10081b109ee30320d8c2071cc9068e0d18fc309ee3eea0d1cbf103fe13dc74a419b86822f1a0c9c5d120bd06462e685c909821e720c7c031003e04420c6c18d020e0424495418d92ee04145774189831225bc0828ae88313041c0848922801b00347708ed3045e3b6a0a9c9a3020a2c8209dc43107ed04ce6588e711995049e66c84cb19ed04860cc90be81f304cc07c8f050282393a07cc13b026a38e2077c67b05c20c62075c2a71ef1034e2d4846081a317ac3d140cf970e32346708609090a1e6c3d2875320ba32c2063c2f1055a04942428698818b085c16c40a38ae2283a04ec43d068212fc229406b854e21243d3905280d3067c2764065822a32f201fc3eb1c1d004e170831a801b00347e582331f41003611b82311f31002e06b872c80130c941de4005807e034a000c00103ea389a000c58b1d5201a4759802d0a9a000405680af018a038407185751d423ab404e826b07fa004c3f9885a8003162c75480691d6615340028eb5005a0174000800b00123a82005c58b000a3ad40348eb3005a0174000800b018610540068eac801701a475982050b163aa42a680051d6a0a141438e9f1d4a002c421400980120a040328ead01863aac06b83fd08420c9c758836d09ee449c3a28427112e00a602790728017457c37786ae800b01a4759854b00d23acc002800b1d5a0e4c0148e9d04021afa014c00b1d5a0014754840b07263a9c191836d0e62244413c806b01c6034475080291d3e210c38b8ea31d320afc752827f019d01ae07180691d6607e45d6820504023a7c7508e9d005309f433f400b80523abc0028ea900d23acc1498ea101ae0e5c753800f039a449c75887450346002a014c0a311b6001475480691d66035c205802d11e61d142c7912706da0dc4193846d08e23aac7588e990052106403586b48147001403485ad0ac1002e2148eaa800b00141bb800508223ab420e8eb109ee33641c68500800b01a4759800500160814750400b800a01a4759802d00d6017400080e1195a162474f827f00e206e438b8ea51d3206141c482bf1d5a07ec06b915f04e5001626780691d6600b4035800b1d42035400286af1d4a0f042a4400580d23acc016805d000a1bbc375915f0ed607dc5e78eab03663a74198804d0069002e0348eb3005a01ac02e800101c232b42c48e9f04fe3a9405182bf0015028e0028001018e03ac09080a281d70c2442186d5227e06e41748188818f001400080ef014742fc74d409d84d60ff42a6842d0e8a449c8af870e80d309dc74c813909b9019620d82810b1100a6000818101f1004e00284f71de63ac2007c3fd0db50036754826b01ae0fe40028001001a3ad420d84211d563ac40398327031a44c489383e306d5002e13b8e9880130394051400580621acc754800507f203aa002c00b000a3ad419480091d6200a43598ea904ee3a641338183026e44c47138139224e0dba002c2771d32006c0028ea1026e423c71340058d663aa42aa80091d62002c014800504ee3a6413383ed0306054a005c0050d663aa413b8e9904ce003c0098eb50aaa002c752827f05063a8474f83ed001a210c75686dd0e6623940d88eab09d23a9a007c0050012)) (q (ReplayFast.packedGroup 6 0x36143cf40a392e2028c31a886f1bfa18443728abb170e13ac4a04b6b8c1e18445b5486f8c8e2e7c63b886f16392fbe2b78b98967708145df4877979621dc1748b3a97c730e42ce8c9e974715c450f4b5f8e822e8c5af469b8a2216a434d85608cff0d442d587090f8a1114223867f1b4d2f6e1538b3497b315cc6fe4ba3890a30e457f8a4918c52d7e3b08961145e37f231ac6231a0e18d4292c5250b3610145cf4ac190722e1a52dc86714b52abe1a883f694b3044401a83490f1528f613c81b90b1a0db2502ca3d14b1223658e8ad1158228fc4468aae93f730f461784b518d125964b289fa8fcb10fc3f249fb940a25ca1b1c36303c124d65c1848716bd23ee49a84bd09862d3a396c72d13f612f447d4965898212fc4b243e586820f9249dc48517a124d649a84bb12752d763228647174514ae153810b068214aa517c6450c8e28bc4e846e58dca2d72213c35d084d2f4e260810b1bc1113622687fa979f2f3c4b484b513152f3e26184b7187d2f3684f8b6e97931d846fe4bc7963a290c56580c516452ece66e8c17170e2a4c3e18be6922b0454000486f8c2238446ff86470216267a3e1c2170f851f8e15386110c8e20dc43789970202217c62389150fc52b4e30882a70212122c43747b3904e04c43d9444d889a1e62567cad309762b3a5d8c2e307792c0e0798d0a869b0d3472c479f9cae2c0c2b78c9918ea1e7c4cd48f5941615bc63a474191ea1d025d6c6b516392e76029805702f92ba64f5856f15d12e565ac856f0e152d66679859d18952d0e1ae8e589683072c58b44278ad2169c4158b43021a109a598c67b20c92cbe5718b1d076a2c224fac507086e1b324f6c4bf187d27ae505847d142127a64fa89e913d61f444f64b2d943e282c2758904962f11942fa83d296072c5c5818a0a962f2c2c2b78c7509723362585ca1f0972282a583d04b13712c16679859f153d2c0e50f89c7185a241257bc0ad018210e2579ccfb0b3a31521b1c01b06c62bcc213c569214e181401684690bea17bc2f4842695e700b42b48467093a0d8c3cb4af19cfe04f479647d18c8e1f42576c48509163172574c48b090a317a559c34911c929b625d8dfc94cb13343b74a05898630ba500c359075a012c21140a3814628042b88c6c940328042408a048147372c23e84870145296e01d83a694a33ddc09b8e7c949732242314a49897e378a213c4e907990dbe213836e941f13046f14191820e06424f7c48d090a32324f0c2810ac112a622184b709511e7e260879e93af111404049d18c8a191c67549c585c626be04881789023049440841ef899607ba4cac12509ae1a724bfc67b002525ee085885287db1f9c1f685a292f33e0c09b8e8692c7181c832495b824a3df24a9c8a308c500968028eef203240447be80251ff91d3e3a783188a030aa428043d592a6256c1ea83d11dcd256e7fa83db1dd1254e775900907b23fda4a8cf651ea60824727494f8f7e141a499c2cb11a924c641389298202217a488c33d121f365c3cc45878c3a161a481c4b119f90536171814c920345fc0bb40f5832e05da00bc01701e91e2e00b878a89d3005c27444cf802e133a1f6c01707d9073600b81cc91ff005c8804797802e1e5a3f0c0170fc123ce00b90c691cb005c8424361802e0d82468c0171959030e00b80c2806b005c01a48a3802e413243ccd31195d13664688f0c869716ac6d1419b87c634ca0a7c1d70a160a9c3d08d7c829b16ac0488262823305340a78de8813b066c6c3809c8177005c03a8119006a413405bc34b07a5009623984d8802f21e401280170b4602ec05b84ee90f321e4451434386460d0a470c2a70202214a194c43d065123668008555202d235633d82e1063d23367df81ff1d21228e4518024918f18142d48b7891470b2c680848f114522de1cd8dee8b0f049415385869153278424885eb08c5005e162801690b716a46c14779854e37323abd02d0a9a4092360c64921751a5e3ab8f84822f0a9c360405f85c602442d5826480bb11f434b84c110b5008e2d0850b0ef1005e02f805d0046005c08b8d01091e0092451c05f00ba008c00b8117822e32f244bc61f076d21e624a802490e73e9c2aa8fae90b711f446a48598eae3e0a42ac60d0c22275a424c4d70996052c4bf4843855a0aa4559482b8b4e0d7445b482386a639623fbc57d06ae124c58584988fe715f476b857d09321e8e2f4846488bf17ac24987a281eb181c07a845f09d11fc64d989c482db05b441147b9930a25fc26b899482db05b40b18ebe8e1f2c0c3878b048f3b13e481f4345845e3b3a007c3db00860c8c0078e0906891e5603680731d8d109e23e8c7c87f70ed46b542ef851e2a9a042c3fb07aa109c17780848f2701c403680731db11d063a089768f23123c211478ba09a0f323c4c3230e8d1e164c98e7113491dae238846f1fc51d5e3ab847308de407a3abd02108e240aa3a3c40b22551d162368f728e8323d42618c328e6b267c2ce89688e6701340f3473197c624a4230472d897637d2395c1a5184d1c9e8288cdf194a11ec63d471799a23254388c4cd19dd1a4e6ba8cdc8ae71a4c4b484bd188513662c784d90e8d0efe1df857312a114b628581d70a591c3e58884d715ed1c3627a8e8e8e031cac80e4401880235a2295c52b056d0dce1b98cfe8ddf11b42378f808dd7) (ReplayFast.packedGroup 6 0x348417b848d1c651a6e1028fd88d07429407988e686c70d8c58a46399722109c64a4521891e147e16583ec884f123c07e837687cb339c63887e3162906462fd81911079048e32e865f04b9028e25989ec80bb0f94213805d170e2e7c341848d0c8e1d846fe84b116f9017621383e500ba27bc0518d0712c2383449487fa81471e0c09180a306a218441f289ef21461e9c37c84271bfa21442028d970f32148481e8cd081471e0c1f2861113de37f421380a30976147a051c42707ca028a213c3e500ba048c2138639170e2e7c5aa8b6f0c8e428231cc05d02460d5c1f289ef084e15a431c8b1d161e2bfc57186470d6a427a31cc7fb080a04040e583cd0bea1192273cb1d161e2bfc3f58ae287cb048c2b485b10ec20f942738639173e2d54323895d1bfa12d45be46398246123c1f280fd0c46146c165837687cb188c09185b1091e15a41ab8639109603f41658599088a1e0c1e583e5173e2d544ae894516f90f961bb8c39190a2bfc25a83e48aeb414433f84b90ae919fe2fd904f15a61e9c58e8d071e2101ae0358ad88bbb238c3dd88d68aeb2b4c58745259a522c72035c06b1815048e311812301a22cb4569885c854b094415241238ec2048c6c2907721461e9c37c852516c6282c5778201175d14962928ad30adf29245aa4525963a2bfc35a87d115c5048e47a812315a6395a28fc9ff0ae2311a28dcdf9142113ae25b8b7c89cf123c2cc896108620d4427583a281fb03f409643e1a2b20c62198c48b16c5034663885711415028e5d18cd080bb0cc472b833101460174311856910ba14441f08605091e02d486080d1140223b21f0c3310c4621746c2851b163a2bbc6c286b50c8e15d2198c3310ad20f84051805d179e123c1a883a32116139a198c0a307c2123c02e86230ad20cc42b58639016a0d5c2ee818f01020e8a198c0a30ec215a41f0848f00ba28043c1851f165a0cc44b0867f1c19147e2478607016a144486080d111d913ae84583f086630cc46fe43e187c223d42b7812302162ba43fd43e187c236143a0851f09d625dc035898289d70f846c2851f09d631dc35d8647031a3c0a275c3e10c460b2c28f82a7022a063441c8d630dfe18f43ef84ea8a3f2d8c507894089d71f6c6c28be287c30f8459682a70ca2193c5ac8571120a130450543e1965a13ac2b88a2d1416191c28683e1142113ae6388997021620e437f863d0fbe32521f0c47d087a147a1b1cb9118e201ac64a40a380ba17ec1f0836309d614940518b1d0c8e1ad45c78abb1cc2413a051c05d07c20d8c27580a30a4b0d5c2b48d850b4e424c52d83f681470f841b184eb06ae028c5ca85690a4a1e0c1f245258246028e1f0836309d6009c62783570ad23b240e580a30a9113ae1f0836309d6149458783e1163a1ad455d86111b822bba292c3e106c613ac2924545970e121c5b14525a0a21e7c1f083630bf61d8429284052146072c3d386bd0b3221bc2a7452596c625045aa8b9f16de042c2ce864706510f86603876117ee1a6c58780eb13250d8e311885d184a30342928b2d1c221514323866904cf20bc4cf40a386ae1e0c1f28c1c80bb028c1f083530ad2396428a82670b4e01741b180a307c210c427543e1979e0f8228dc51b123e12fc48e451b8982130c56e43e58bf61b921f0c0a307ca1e0c02e8c4f084a17ec28d8a4315c624ac59783e08a371e0c1ab85690a361e0c1ab85fb0ad2123c05a8b170202201a28dc5fb0a361b962ab8e11054e19a423c8b4105690f9602e8783189e17ec2a983e50dca2bbc2bac57515fd1b9662785fb0f06155c3348e110dca25dc23e89828dcb20e453c8e1313d50f9631e8abb16c6250408587df16dd028e31180a311ba028c02e8a2f1c1a1094218835107ca1a6c6068c0717ee2c3c6ea8bf715251a6e5fb8b8687cb1d842fd851b07ca2c8c5878aff1cc239521f2c5fb0aae19a41f282a7175e365c40c451b8bf62e1c5d38b6f183a39521f2c6351a49028e517805d1c1a10941f2843101450f963a085fb07ca146c5218ae3162a1a6c577451b8bf6155c33485530c7a0a9c5d78b5903b2149c48b851b14f10f965c885fb14aa1b944a083e516a91a6e1f2892a80bb20ac34d85690b5218e42188761179e01722b7c9050ade266a091cbef13b50176579878f15fe2bbc4958e57024601723c7c78316be25dc4c189a5120a1e3c2b7833d1512266a5afc5fb1bfa154c2ab8ae90c7a19a454486bd067a072c28d8baf16c52bce3288b950d762bcc544833d0f1e2f8a5accc710fb6265a415c69b105610c431188dd90ba1d845178961165a2374623899716b2130c19848dd854e17ec2b88a2d120a27fc28684c311b92d666238d2516a7130c4cb4b2d972215c44ed4a65890a2bfa198c4850662260a46ec8dd1c2925762428b6e90571a6c2188b5e8d3729942d485690ec21a6c1ab802708ce395c0e589ef21461e9c37c895d198620aa4aec7610f062e544f78bd88d3729942758a650ad22bdc8bb869b1cae25748288b530ade2cb25a9cb1b16b22d4a532ca65184b18d42b88a1f0902284260ecb87179312045b74a65884a1d846068a2f17922c3c57f8b2317ee29925e4c5710a4a2f245fb8a1e96a733cc5a98b98981b33440d38996980f301c4c984b71961301e24084bd13052fde2588bf5897a262a5f8c48d19b918d62468cd089d7))) (q (q (ReplayFast.packedGroup 6 0xbda161c7bb0b221dcc13a8efe856332ac25b898e855f12ec4c242ad8b3e290a133c6b505ed04d649584b7161103e643383a4811f191c28685291bd614fa035c06b011e03e42428b6c81f301ac2458485011e184423c805d0c46318407e86270f4e1be423c82c9163a209c0808135084603e41cc8f7c811f01ac047895c82a3184432382f6811f023c83b806a811f01ac242848d011e054402e826717a2184431387a70df20aba0a8c08f00d61234242805d1812184405a81010c4e1e9c37c882715a1023e02e806b08f2023c24282ad02c2188c1648150811f01ac02e808e855f02d4080882715fd0ab630886270f4e1be432388ed0b3622e419e84230202209c490878f15e9099e30886270f4a1c0c15682e702720b0a0a8c5b10c2201741b1815115f20ab4133415192c2184402e86270f4e1d7407e836315f22b7c410850d04ce22e482f85db05620abc19e8047067e212c29e844515ea1b0c1e583b520b605447ba43638c220a9c1338c94811f123424286110c4e1e9c37c877708f2398464588270202023a133c6270f4e191c2fd850d117246c419e83e480d701ac5cf836300d6017430886250f4e1be41338b1c86c70d8c02e86110c4a1e9c37c806b163a36441f1891d1c2628221f1c05d0c2218943d386f900d62c745d781cb07c6209c08088ab06c61ea42fd8c4f0896384c55043e386c6017430886250f4e1be40358b1d0fd6288c7098a9886c701ac58e805d0c2218943d386f900d6364463b805d0c2218943d386f907c6017430886250f4e1be4216806b09ce0d8c21382eb19d5139e02e86110c4a1e9c37c893100d625843d485fb089727f43608a14885b01ac611442783ae2eba035c42700d62d1c55d805d13b62954108c62b0f5a1b7c14781d1042204f42b24427885a109c03581a51281109e03584270c522aea213c42700d6112c2ce84e68897109c035844b09cf38c45aa444b80ba18ac3d4806b0bf61b045be442780ba01ac4ed8abb084e2e42216c06b168d109e286859b03ae22921bbc1a511b90d8e3088baf03fa1a520c8c28f150501ae035819100ba184431287a50ea61c0c3d386f906c62c8c57f851916110d8e6c887b280d701ac0c8c42d084e0d8c31182cd0322017430886250f4a41543d386f906ee112c14f8a43051e123c7ec444b804e1492216c4270322017430886250f4e1be41bb89c687c72ebc41381cb02020f8a213c3630322109c0d78b0e884f017430886250f4e1be45d78827039604041f181af17650f8e1ab90cc86c706441b1805d0c2218943d386f915b20dde413810101690d8e4fb819100ba184431287a70df22b647098a6b06c624444138baf06ba04040e590cc86c72b6460b819100ba184431287a70df2191c7088827175e12ec08081cb1156300a0c8c19106c6017430886250f4e1be44cb882f16290646213805d06c6184431287a70df21ddc3fc83e30b36191c577819112550d8e1bb842d06c50dde1bb842d0c460b3431c442d80ba184431287a70eee1fe42cd842d03a6355421386250f4e10d452188fd15dd109e02e8623059a0ddc30886250f4e1ddc5a886f90c8e109c291442d80ba1f7c505844b138d0f9621d884a86ef01741bb83e5181a221c2cd8d550fc50f9630886250f4e1be435b4377907619fc21683e51c1a1f0c6aa837687cb15d41f28aef1a5a3552216c67f1076017430886250f4a1c0c3d386a90eee139c3e188e30ff21f6421689a889cf184427381af19a1139e02e86250f4e10d42cd8d55111a139a47ec19b111a2b8a33fc8fd161619fc50548fd80ba28943efc7df138d20ee02e86110c4a1e9c3bb86f9123e20ec60d4797821e04343cb47c38f8606bc5f2473b84063f521f1c1d7089620bc47e43778c22017431287a707c6188c24b837687c7166c1f18ae686ef188c1668377120645fc340873a923f247c4f98a671c262b5248fc7f911eb26ac43681d3147520ee02e86110c4a1e9c21a87a90c8e166c44682f7159e23d441d89e88c531d845b1862916f924766c88a768d6f2b6435b88268f672bbc3d98c7c8a4b14943398b2292231674601444b8b36413c3d286470c220a9c2258dba8f871f0c0d78a8e911b166c446490f8b3a2d52446c7550a1a37ec0e5833d0b290f8e21a86a900ba1d542868dfb07c6072c19e8adf0b2a2232035c06b1809240e1bb868115e123d62cd86470bf61f7c56785428fc706943f148ed95f220bc4c048e380ba1f7c44648dd92b206bc4c940eb81d6267a291caff080a0cf4291890e90df180472345cf8c1e173a0c9c5c903252146240890286c30d341b0483d8cf6141a1a6c51306991e560378794905711146ae481d8302364c0c1917f1af1206632c8657031709940c5826280931964024804b02f9114e2588452900f180486946a58c8e25520f6c4b903d9100613784008517033435241f78b4e07da0c9c64d032503ae30880ea84430a2c110429781aa0a5a005c1870015059e06a8166816712d405947a18c021e82325c64b10391fae02e862b0f4a1c0c6ab87eb14d116560a6859521911fae5298a81085a29823f1c1af12491f7e31587a70df21ddc323850d12222d42047caa316a1016600f808f00b2369a3e8c72720291e7e51b856086cb01641b2444b8bf6143445c844b0a7d1e664b684b718b112f625884bd130d1e3e25b82fc8dcb) (ReplayFast.packedGroup 6 0xcfc6aa89fe88ef182c4828d67133d0cfe6aa83c1098624120cdcc4716a6066a0e7c5a11b8d06b62d98bc28337182c322896105ed06163b88d0a823f2c8c069862310ba14a40cd8b1d15c62ae43d3877716a21fe402384350f761ebc32087a50ea64154305833f161e271c25d81cf091a2bfc26885bb099a16bc2da8185035a047c3a38476833714a455c87a70eba19ec571819b163a42cc57f84c70b6e2c220cdc60b03362bba133d0550f861ab45c88267197114a60698b148327064c2e582f68a1341f454d442d850e0c6a066c1d11f350216066808486df14a428343638bea1e5c1e6427d800e0c3c09440eb9c82001a069c0d30c4603ac13e806b055e14845ae8b55179a2e1a198c4bb07810abe4878b9e84fb034c5b1856f1575034e13e80d30c2201743c182af0e160bda157ca1f097627fa069c0eb01a611e40358c7907d9034e075805d0c0a0abc2d4806b16f217bc0698d19072a0dba157c05d0c2218943d380eb00d60abc17086f90c46209c08090a502ee29748bf82fd859632f2157cb0915c62c8c58e868915fd09f602e82af04fa0bf423c861111c21eda17ec2fd01d609f4157805d06c616a4720833110b61f5c1ab83e981a61e5c86643638c2218943d4871d1516313c2fd8a93137a29c217ec0eb00d60b2413ec36304fa16a4075806b0c0a0bf406985ef1662414217ec78301460d8c23c827d0b5203ac03582af054e0174302836f0d7a0fa435d82fc87d3121c66e8cb11b6a33621b7c67b166220f444d839104710d8e13e82af0f06017430886250f4e16a415385fb06de0cf406985090a2246c41f4843f06c50fa60f88cbe86df017430886250f4e1d2c1b1893d03e21af465f436383e21af463a43318bde001c0698d19073204a48ae86d905e509f6157805d04fa0cc4828871c866309f4627861100ba2a2c0f6ca7903da2a4a13ec2af00ba09f4709871d0cd21ec455c836e84fb01ac13e84790b46131c308805d0c4e1e9c3ae8aa114e229e454680a30fc909f6075806b05c20abc308805d0c4a1c743d3874b0eba2a845388a7904fa2a32157c2af066239845718611055e0cc458e86b5163a191c5368b0e866303ac03582c98c461482157c05d163a1ad4323861115c62bbc25f82f684fb331c3fa87d284cf0bc4856415182162d2c693862481d703ac02e874102a22d8c55d894102161d8419886250f4e1be43a588a482a303ac3a0805d04ce31dc35d815084cf184402e82670c4e1e9c37c873510722eb2133c26701d61d0402e83c11645099e075874104ce017413e426784ce267a13ec61106c5099e02e815081d703ac02e82c906ae099c4718bc9055d099e308842d06ae03ac23c82c900ba189c3d386f904ce0fa430886270f4e1be47098c4f04fa2a2c17b42678c2201745708b1d163e099a216c0eb08f20d5c47182c900ba215431387a7138e21bc37c835700ba1cb41f4c0d30bea0fa2075c2c900ba03ac47d842d173d03ae30888ed01d6191c44b85731a4123b65708b1d0c8e1ad4690486f939e23dc43789d891c715e4764472d8c22313c39682f70b3b19243238a14855f17ec5a788b7170a189c2ce82ae8e3b184438e8e12916f18343088b82859301741ab884b0ec22f3c2fa878301a60b22401c85310060aa459a48a5904e0adc6c08b62912f243c2ce82a71ef225a20c1cb1d15de2c3c55d864703050abe3d486c10f4e191c72382af0a9d22360cc80c291173e940fe8fd4910f290c48b882f14a9122e45b85a28337122c0cd484d91f2423c514483b890a329a177c2ef146118a63148a2c8d1f0e5c34747438b4e352a25ec4bd15291a3e332803b0d1d0eee01d802104c10c9e3a181fd1cdd0bbe1778c26802b0c9c00a83ba854b04945b1405380a60a923c7c78f1a411fbe41481f10fdd187630e8a248f1f1e3c17b48299896168467247ef8fc62e42161c33f05851fae246893a80470d0401147e38b422d5230ec5a113fd186630e8b710c322e6a30ec61b0c3a326a25ec48d090a29f2158c4bd05611f7e84084208fa301a463346d38bfa1b4a244cc730912334a3e1ccd10b42310a3d9c4970fa1172e2e586c281f303e41f844eb89d625023c7c60d0c2224d23b9cf2520c5134642684d110510b9e173888b12e91cfe0a181391ca105060a08e788e6f12cc260897c860b030418246f598fa35cc63b46df8dbe33b2173cbe918320b9c5c546718c8a19c236fc5a118a51b0e2fe8db28a6314c43f7834118951ade1b9901a8d2b0dcc59e45cd9d0604dc7be43c387860cea0facb4903ea17342648ca88cff12142468c36830718440f6416d8302060c148917f05a102a60b680a88c7307fc68a46298b362892063cbeb19de2e440638c9482db07fc0b645d78cf2225a2c8c5551d25160e2a5854d200d15d68088ffd07b63bba2b2cd1b1cc6080c7cf453f850e459a294c4130a05148e8228fd10b1a40da099c523026514960928b888267323467084d70265148e73890590265146618f8319013209fc39f40a3814641a2273cc35096e257a06fc8ab00ee0d742d38fc91b4e014c3c58e3d012602bc06f842b212509f613e84c3096a244a13ec90d096e29ba0a6c05f029a09f437a43258ee6411c19284070e6d058e73981632329112e5b284c1128510b6323890f1a410f962eb845687c70c042c182d886c70a9c4bd42c9989e)) (q (ReplayFast.packedGroup 6 0x1ec1f4885f05c626bc07980910b520a721a6c34d00f701ec297434d869a0b8c1b0885f01e626ba297c353219107be30b82f103dd0f9615c8dc50dfe14bc31e83e489ab12c42a9863f09a918163bf82a70c751796300894c88c3181423086570bf10fae6008b9d0bca0fac0f345e58bca078a309c7dd029a1a62304c9df029a18222b2c61b0c262ea2193c3270ac9140628088588e1b007439246f18de226620f0cb9d03c11c2e08788a28de31c2c3788e0314891c2e51386f115391bce2ab8de505ed1a760928cc10d391bbe1788810886710cc60d41638cd219ac0b146e583be077401a45338a66300236ec17d02f203cc43442db85b621b456a81d114cd1b0633c801286ef23740d38377182d1afe32f865d053e1a3446882628d7729d45038aea890312046d846b78c022182356c48f0f891a5e2188aae8d1304b48ab801b0bff02ac83945cb9fca1dac7b7846d1ed10c9e193820303fa397c2388e488ae335c409f814311bd157e53c828f1809156e09c8f691ed63aec2ad8f668a7f3efc0fe8fe4864f0c9c2388f5103fe393228ac73f12f11406377869689d327344ee41919422064460544cf81824882193c3271f3913160998ca2897b22ac069447791461e2c1cb846288bf16f427281f50d6d08e62bf856b047110ce512828f15350f0e22f843310950db60dc827106d90d8684a803503be0d821bcc3790785117e2d4851503ba1182219c5f51a82228a1f4c35d07d110a61ab884a882b143c35241e983d220c46f643eb990e40ba1f3c5ff0c022bba1caca21034e241a1afc28f14850d561aa89b713710d560e981d9138d0d0e0c7882a864b1974332831e804717f425f8022862b02dc472835f021e108a172c4f91f710b6e28e88f4852735b458e42179c120d0a0d8cab30fc1064e38486dd0f89060e37c86a905b5053602f806a811b02341aa40f5886642da02fc05d00bd033e53d831880bf06c40c1835102d6060c0d880cf0c461db442f90c907ce0e7422e809111ce45fc08687e70c0e07b41c2823907d603d431085cd062a2cac02f81bf0f3d03d60a6907b09d20acc19b40cf8c46033c30e816a819f033c0c1816b05c2188c1ca87a70f4a1ddc82a80f503262d4419e8501059647640434193963a0a4c5488a611502294c262847681eb06c41ca87a7086a1be43bb851d1c1a1e0c3b0818308920f3c08084bd0b961fe45a8804701ea064c22f86e5104e12c45238acd042e0c9207ac7a70df215c446140cf82d60b840d88183019e03d41a88500819f1d8425e86250f4e1ddc08085cb16a20cf40b581830fce0b943aa81cb082a033c3b0851d1c1a1e0c37284b110062c2220ac4cf021e14fc0f5855f0ace10542fb88a2882b0e2c1e942e582d60b841728761097a189420a81830a3a38345bd833d0852040407a850088531d8425e84290c4914063448176897b188c3f58bf1097a140473044298f4a1c0c3d386f911860a4c55d842915fd10563d287030f4e1ab455b8afb082a2b1a356c6a90df20a4c16d8a5e8d13426c1e645cb963a0a4c35f8a60872b2ae431586270c22172a0c1c16b0362060c04885ab10be239c079829d9b322eac6d341ed872a0e6c3b64183853a147470687830ec2060c6ab81ec8bbf179c2ef429d82d606c4344809111ce0a740cc89a08d1305ac33d82e10c46146230ec67b05c214661658518853b10c46f741b1823e072c14e811f039606c468f905f0a1a2c72305c0331abd0b6e8ca87f505b5117e22f8b108bcb095c615419383262af22e5cb8b09022dca2dac555204505ae035805d02d513ae21888bc82d705ac5918ba7038e075c51944779aae2a920c9cd5714ad05ae23b860b0b9622e419e85b51572064c2cd87a70d521be432283c1143205ac29582df0cf617941e983cd08f2040427587fb026905ae5e58aef16c61a8c0b5919488ef172c2cd84771255172e58e8ab90f4e1be45cf8427145916d62da8ab90f4e1be444345b58c16341458e87d9138d15c655c87a70d5234145e38aba8a5714ac25884b7132514ae5fa8cb0832714ac2b8819313fd14ae2da852b03960a760e3852b03961f8c14e45b583262b8a2d9c30900d5064e02e81928adf0aa45ed41938ade130c2d0852b0396064a2b7c05d125614ac0e58a408167135c05944578682115a295c11f00d514a626185a10a551346586898f105e2e0222fcd57152d10a620a8aca867f123c33d819f0a0e10bc2774229821221e205bc445016d044e22f87f6809341cc024803b009a007440c804b0be2013c1e68d5b121208a46d28dab003e195c6d383cb1b5e350c1ec81131b1e05a44b38217128d0cc632a84e50a0e10c47e78007085e1bca08cc06f02310b2630a84288177014405d414f8c02053a133c4c70e19073e88d817c8363168457141ad9aae26e20cdc2a70552272a059c4430165047e02e81ad0336047c0d88d55146506c62d08c54835b066c0698cee8337047c06981b1067e066c19881ad13fd066e08f81b103362f9c2d98a1e8363034c62381b10976066c55c87a501a6099c1e041b18336034c668419b83360b2455c87a70eee047c069896109a2073c4ff81d70ff206c40848c30839f047c26880d312c22ae43d487a70c8a073c2fd8d550d82280a268c0d312c2182c32289fb05ed073e25f81ce867f16840d6861c8337047c06989610336) (q (ReplayFast.packedGroup 6 0xaa602e8a791aae01f202bc16b08f20aa4203840b12fa260425a805709cd102e20384c3096e30d402b8c80880f1cdc3cc42a988f211f415484b718d612dc5e7805719710aa64bb8bcf00ae265a05bc52b0ee6123423c805d090a31fc25a867f016e0d443e286e902022c3c53e8be71aae0aa431a88531b0a22da200d19517cd0ff6264898c87d30a3c54943d98ab63db40988f228787415c0fe87ce8767155c36986690bb10d7624a86770afa0b14837405786ba037c36d805701910ec602e862686f3142c21381d70ada211a064c0c908450d8636d80d286bf168425d8284869b2ff403c43438bd2208a03cc9e5142201e450f89c7055228cc37789da852f19dc14b433f8a2e0de219dc35707850bee25f845685df181c5bc42ed89661ce210cce750c31078603e8b20832f057432c8655190e0784128881b032e21ec0f382191ffd023e2cd808e857b1cac4d1425f80c618e2082c871091101e6519807913ee0af44ed407980f2271c17d848f141501e603c851f020901e603c849114160bec4e34079942204144e382fb1416048445481011466271c4ed82a713ca01e417889488243168c41e88c10c060b841cf857117420434087812102f20cfc12f4105938e241450b84b7020a0bb44ed81010b3a0bbc78142fb867628c417d8a1313fd0cee177805d14660f042598a1685f712fc4ed82a71b9a2842177c62905de28b458380090e0d0bbe4638b06820b241451889c7020a276c02e811685db276c48289c7142219ec41786ff0c7a2b24505849101fa108c44d8570857b0af450842c79022176c3ac42bd85d6285c4ca82a7138d0ab62fd86f28013195400442978cf20b9a143cb1d050e0a5c5a88ac4852f2c7428a828716a22ad41788b18850f1dd482a8b0f16462bfc14985ba84bf20f4598825f12fd09ce139891a84df14946474267a04e3e32131c1cb020212f201ec577007909861ab80b5091e015c06440f988620fdc01d80f8849f456418d424192ca249c4c0894b133a25ca10cc24f00120ef210bc66f1f55083e39d8e78841b160c38041d9932226fc4d381d913a905462608150841319f46c142038d0240a41e641df8d0224020eecad7195d01de5a1835d00ee0d8a0e9c6991229041e08381051559052e55d81f1138d01f602e8b1d159601f45778b09087e17ec0e986b503ba24ac0a58d1f0c4e1e9c3ae84ad0b0a0bb455d41d380fa2bbc58484b30c9205be3b082f6826b017445c407d94ca2c2403e8ae3096a19243b08bad1bf901f60e9807d03be2c8a03eca650ec2017403e86cb0c4901f609a8b0901be04041ae85a712560d0c6d3807d02de052c56541ed8c1e01744288481084a0ebc84941df80f6290c02e8ab90f4e1aa458e8acb018a2aea0eecb1d1a0e01ec15641d3829a2c520d6ce8504063f7a0cdce7b1d0906064e181d3147d03360f1818115362c5416780cc830307740cd83550302290c0e38a548303066c0ee81ad06aa078c14f81df15b20d7c0c041df833607746ab41ad835a271a0eec19b03c6142442e82c7165a03346ea84850a35033614f8433019a28920cdc29f05de078c3788181859e3e6a03cc19b056d00b601680791d2e08247e34079841e082c734402d9fce39dc1068fa2801b00b403a8079127e0034407417f8cca19743a7832482f7099c3ce8e8e82b718342b24111a0623bf41ec903a81ff08dc105826f09b903460688c7a81ef163c02183db042d035e0fa80cb829a1c5a064c115022203dc1e9408b8cf215f43684067833a1cf201ec61f0931005678f81ff1c8900460398014801317bc2d4800906a611a2004c07b079e16a41168009002207741208539048e32cc51b876307ee0ecc1d7839f07620bd446782f3057a0dec20580430302032a008c5f30bde179c2f8835308c100262f78d470cb201ec2d4800904c621d40bd803f07320042004c6590bde179c03d85a90a720fd4004803d04c21d8c1fb8b132116103c072839f06f60be406188cf05ae09fc2b382890aaa0b545f9403d811617bc6a380ff00f6056c2d485ef1a8e0024045822d007a019c29c83f1075e41cc17988cf05ae0a2418b808307620b541fe854080cf14e41f8908b02b6057411f80c9043216e40338dd31bae20746e8855501ae1e22033c21900ce03fe839816c81930a1c441406782ba08fc1e7907308020c5a01ec15b13620e7c00388cf05ae0bcc17d9179030203541bd858d080e0db2004c5a90a7201ec0ae823f079e02fc0bf803d0062369c5ff842b02b6067c1f8839f22f20bd416b82f306560bec1bd85b9001203548ad8bc0807b05fc2d4853907ea07742b485ef1a8e01ec0ae823f0cb20f3c11686e50192056c01e80ff0636067c2828d850afa296459e837312e21cc437a80671cea189c6ba87af1a3a190409984fb0802376201ec17f0bde17c44d8839f0676001c17d82d705e60d9c0cf9179007a035451e8e0a81ff14e40ad80bf015602f41fa815d047e0fc41d780ff09ca077c39485ff119e0b5c179828906560c5c18591b283bf057427282ff034103fe05e83cf09e2141c28283a10e260ec41798289062e020c1fe82972355032629c865900f60f3c2d482610ec60fdc58983af073e0dec15e83b105ea233c16b840b008609d4064407b80f60d3429c90c903ba077c171885f135e03cc07f81ed17790a7669b90be80f7) (ReplayFast.packedGroup 6 0x15c2111c443029d02a68bf86810152088c3dc84cd07f9088e4668483111103f607e80ad00f206044328381064d02b601d868907060e4c0148113015a02ac07081fb00aa01e40c08679060e0c6c28082df044e0b5412082e517ce2e1c178812504462a5a172c4f505c90b561b087f0857f012c06442418a7e3d642398fb483f70154272419f822a0c720acc18d04021362058c18d1101015633c85030a0e015405881e305be0cc46d182530636067c8b140b182b20ccc33c85030a0e0604198836f02de0afc68880790c060c9c1878721016207ec479824503320fbc28a8079119607fc12082d507c9090672581391cd507ee8ec916282cb0d942b8415980aa0ccc33c85030a0e10dc0c082bf1a22022c03c803b13ea1b9c839839f1152429400d81fb02b2059412081d7125505962de81650faa11fc10084710dea3e4212dc1fb13220be419785be80ab19e4283843700aa226c0c7c6e70fe5015633c85030662231c08982bf00aa1da4090c87d0ae1015604586790a0e10dc2818331118e15f40908d110dae015424c85e902260afc2b8825b0229048633c8507086e007c83982bf02420d246cc85708243007c33c8507086e41cc19983a90686063c0908d98868719e415f8570866719e428382bf06860e241be8031003e0ccc5de85708687344433c848102aa10bc3da41fb96fe041e08381f103f50cbe4598a1a8117284c04540a580764292045c4e506860b84045803b02fa1274246870881170cbc0c080a5161e120c1a1808b03c60b840ef807907de12144c84343814a2c3c19783430d02045438686a10db6115c1f78361834e16fa1a1c181014a2c3c24183430d121c3c7a281311f150d0e0c080a5161e120c197807906861f142034343825a1da438788cc865f0604052832f161e120c1a5870f09ca3872197c4310cf2141a18ec18d16fd0be60eb85bf132222cc35d40a59426029215fc8c10a050a0e18e82d108e20be2052c679094a02941a181e2814b19e42528283065e0d8425d80a502de0c3c0c084bd23b2455c25b8f1b1f623d6415f8106814b1294141832f06c2060425b80a48977169c2be87bc814b01e40c084bb03a22424791820b1e8e15f405244bd8b7e069c4d944bb831a3c6a25bc47f090631ba252c5ab05be0a0c197836100f2060433c834b0bbe13940048499094a12dc16082d303ae1f7225bc5ab00760e6436a44a58c16300409682a500760e646d342a586560c7423782d085070cbc42f807906c2022c0c0832f05c2077c252828303c604246378483054a3d62141c1d103ae0a0a252c1e3014a3c6c780846f09ca3c72240c41d010215ec355432f86c204540458d990c0619e4240832f106a12740c080790202029434083ee865f19e430189bb01220cbc374449d822a122601d86dc814b07440eb89b31352029453a4481822a21f43b48c01001226ea1b0c079030219e408984a50f8a1c2408085eb0be212641a5856903c61204170848d093a12241b08d950dfa171c0f884b70ff2120c66b44b78906333a24ec1d103ae2a6a246c03b0e32426c0bc44898d023452240c1130e1217c41a581e30f8a1a0403c8457090212244c883611a2912260c086810906078c03c8181090b049412f8e528903044c0f187f107dd11f63b981a70ef231ba0f5c1eb1cda1b020c0c18100f1118633c8d1286d3075c2b68368868715f41a1849888af04540258192889f069c587440b8d4e30040968570880f04542b843e597e607c459a414b82962c6a083c107126e042448c43d987b207f478d81391e010d0625f81d70b420d041f243ed9732339463a882903ae0424302853083030aac0c0857b1931060615586790932187c64c408f811e060457c408f83ae023a12dcd990dae0d945d58b0309390616132818504b50f5e0f88b62855707c45b742a98c1624bc36b416f82de052c154416f85560aa40b78679076e17ac03c83d703e22e9c5b78f2d07a604541f68b87099a139480943d780f20aac1548679076e17ac1e981f116de11fc5b1436196de120c5c342ab86c20aac154436186c219e4837857d17210d8619e82a902de01e429681d71bb90aa633c906f0afa0aa2174c3d30ee50aa603c85d717320aa417481d702de365437e85c70cf241bc2b482a903ae1fe42eb8cf285f717ac5de42e98bae3392161c34120660bea154c5d7163505be2eb82a9163605bc15485d7021231d2154c2a9055707c403c42a982de2d8c0848aba82df19e41db85eb103d04d658a8bdd172103e61748b34816f19541988502811f074453f405793de20ec23c907700ae0d840e5805d0c462ae43d386f9016a040415d81e080af015c2428c9480af015c2428c9e80af166c323805700ba05ba02bc14d00ae02dc2d8808f096a015c23c805d01f20d843db81cb020204d40e382bb0cd21ec4313860f169904d62428ade81f3023c25a8c46811f02dc02b85b101f201743b08057055204d431387a70eee1fe4023833d0bf611e43d2808f0a1a10d42428af5186a355c40382ab07ae0b0a154c485190503e602b805d01f2121464040f98ec2189c3d386f908f20d840e587b702020aec2428af480af1cbc25a84b31866015c05b847915da169c1a98d8501f1015e83c805d00ae113c3b088b880af028c28680570ca201741548c630c1e189c09a905f0f4e0cf40e584350b29))))) (q (q (q (ReplayFast.packedGroup 6 0x12b4453413380de01cc46284af117504be3b281218cd602a409040ad825e06a4056412f81421fa2090c06f00e221fc16e888e815b02a444740a191d202a405080ac820f042463740e590fa05f2056c06f00e6234c44788ef119212ac265863f0f9a1f1c43140a1815201bc039807101420b8c0728d8d024209340838f9302e23c840d580e505c619dc05641218c0619dc07289bb02421e4c33b8fe11f9e353a056c491015904860368073020e1e5417180e51b1a092476882451dbe08b41818ef109e205840fe8166820f0b8c07286030cee26ec7f08fcf09a602b2072c07300da01c411f81071a8a03946a64107847e321c0488107196608ac00380c109c5041e11f917f00e601c46bb8dc30d621bac6e440a18cee01cc0368071014208fc8c18d451b8626c437585048143125444980a1142610dc24a86770a062ccc08380f302e20484025839f07260bec24c41219fc201cc0368ef9028638b2083c495086e2ccc332817d14ba1efc00d86770a06066409585708143284c24a86771b1a224c21785030142066427740a18cee12542818d11014205cc52e87bf00363bcc2b840a191b601bc03680711d821e540508ecd0aaa152c76283871d9502a605488e901fb125400940e59b360a72056c6031b1a26ec0dd88a7097e2262054c8d311d202a4056801300e6124c44e8267108902b605680731042099c40940ad80e601bc256874d0ebd02a64568825002602a424988a0815312e465787510cd2364442740a588022c3a04ecdf304c9022e5c98cd3197633c40f78bec810b0ad40f0405b8c16062a02ac3551535013e7eb830b1fd500e66b08d650ccd00de211804f12a5005e70c85cf1951004e33c8d13002e00ec04e8675214a005c0b7809d01c241cc00f818100f2015400984b7007200a4187867500421a2401d808b0cf2029401b8389073e05640cf40378cf205bc0c0807901160154009801700761a2425b809d061e008433a80e1005200e4839801f014a00dc02d886702aa3cfc0de822d031a00047a08d2b0109016e33c816f030201e404580550026005c01d8689096e027418780210cea0384014803920e6007c052805b1b71029626384811272210412d81071e9208b40008f0b1e823cdc79c8f3504f60a2a04ec0550026005c344803b011601e433c80a90d9a41cc01486e7003e02742408939014a041c1ec40a5802e02a436680a4813b060403c8055002e004c25b80a90dce0272054c18100f2015400b8013096e00ec071908302be02a405690a5031a3d24695869280b7041c2b48d2b00b502b64348c010afa04cc82182051fc902a60c08055002612dc8418079013b04cc29f40398052063a00bc0170afa004c01c8aef162a00e458d81810072015400984b70116005c2b4850b013a2b8a01cc18100f2022c02a8013002e15a43b980a9015a142c072843d195e00e43a4864d0f421f8a072c01300f20f5c05440ad802631c40c080790116015400980170ad2016c3888134815301e40458013002e15a41f6405b961e31bc3e1843d00b6333c62081d702120b0a02dc7c3007207c45c040398ee636fc6e7877c802f004c02a808b00f205bc00b82a910ca0c4c02d8039121610441d4812f175615c201cc16f0116004c00b807905522194189805b07560eb41968164802f022c02a80a9007201e400b8864807306f401c40a98cf212642f385a91b45016e02a808b0cf2455c12780bf0073242c210401780261da409681208027005c054801307a6108c08782e113121f8433c85f70be2258c0f58245049a061418d40138cf2344c0b78013073215a419e80170152060417081df00aa01e433c838105060c9c4b1830f0a6a0fbc2de828703ae14543fe8483090a097c74485911719004e054867908b6118c52580390cea438c009403980f202a400b867908b6118c0868a4b069200e443280a90cf2116c52582e10932177c2f485ed002e015404580e5131210e40de88e5048a072201cc0a90cf20b8424c85df0c3e17a42f6801700f2108406080af20fe07245db8864802f02a41708679002e00e41e9853b0a72177c24c4039802e02a433c85eb0be2126429b8962802f02a433c86031802078c00b83d30be2258c12b82530cf202a41e985f105c2258c18d8a871a15005e0b789570c16078c054818105c2077c33c860300b6079c0e180390c660e641c08283002e095c0be40398cf2182c045805b1a26079c0df81b30152180c0f1822d05c2058402a80790932179c2ef825704a602b445f803912721f7a01cc5bd079603f409985231fa23a54138803881fb04cc5dd40ad8cf202a40f18d1309320b842ef82530302077c02a80790dce0e0c1c99083015a04cc10285ca815b015403c817b170e07c466c40a98cf202a4056804d02261a9c06484630732116a056c0a9015a03f429c840a81fb02a405686790932116c2f384630e1a1a9c350853b1b4502b605481130d4e108a054c0a9084602a415f811303021a0403c81fb015a0fbc0eb810100aa022c2b989d10e2e23342418b870f863c0a056c05503022c3c38784831f1604940d3891881530154045816f03f615cc03c81810c0602b407e846102260d6471f80a9054a089c08087210b321e0c1f78241161e1c3c24188cc848318040eb86fb1b59089e056808b01fa01e41ac8e3f030207ec23080550152) (ReplayFast.packedGroup 6 0xdd419f80c3018e36142728351040607d406582cb010e027c4f040cb859a18247f74073a17213940d080cf059a01ac039403980ea0434048870b062a05cc15982ff0a3200642728351040619540ea85f90c4236140f4809f018e07d47fd901900723eaa04fc4e50742027c065880882071be43ae863509a21dbc21283f1075e129c70285db15f220b44c040cf8596033a063c14d018d03ae01184b10c9207d4364409f89ca078c0fa86f1031d01ce0fa8de680c3078466f8e3709621ada022c9ad0d75004673a86250f5a17843d384350c4607843c18151133e25044cd89a5054e071c08b850f03e616bc6bf8045020611342ac8301036a110421f80eb1a420044371859f168a165a02fc62303c220dc4a040598df22ebc3548cd5151e2f9c16c86a310d608d424d85e4806f1e6c4e04029803219ec16f85ab00e626ec04889c500b2321c0f3818a804b081403c4023804a00a424a801300450096665802515ea2c3c558841b158500965be80290046004c2498ccb190a00942668142804b185c3b98029002611e40128c6f024a0772012ce8d18d5008e6078b090046332c5be82a705d62044642402396fa008c6658029054e0bac658867709221a74642402398d6008c01281d113a604246658185190900960848ccb05761bdc3818b7d054e0bac5068c84804706bc6588a8d006e00a433b8ccb092a008c5bb80611901008e014802500be008a030c2a70301008e0148309110a17ac24a8d1119960b14348856900c20e44425802280c3224c014405f812216ac2c5843107e500de184802906ba00a46658b7d022606bc175877318de1de46c886f70df2415438d86730f8e0c3413c8187081a035404f4029999201ac664805f16123324665805d15721e9c37c8cb91e860094664807b01a6072c5848ccb00ba20545f04025931600940d28c0e804b00940148cc902d632e2014c02519922c245be898b00ba0a9c0b7803718d500960098493092a332c08a87730312139409b802500c2067c0d48029130906a63b9801308f2191426683291ade16646d1419f8026124c24a8137004a06243b9847916ce25f441786ff0c7a362422a40618026124c24a8137199611e403c80250312067c0d48061087a161c5ba4137826e248a030c189004a376c03081d1149d06a663f81a712f9067e3b9870f18b61e146428029834e00a2011c645187e32fc0118c6a832b007c84741378026125422740f18076099201cc52719d9006633186070072122430182cb003204da01cc607022a198c32d86030cc203c4165803881e3181c0c640199a46198c32d86070cc2067c09e8195007203c400c4137826e348a0cfc19f1af504de331865b0cc204f409b803903b635ea0cfc1371a45066667385af19dd061615382b70df206120c7ce65026e3d6a0c2c2eb0e0a2832085c54f0aae1f24085418185d61a720bdc2171f5d05be0e38263022d059e5d684db0d5d05962028a4d0a91053e0a7864d06f102c608a80130c6e02c403c401d945600741a28edc810b015c31587a70df2188c042416185c2073c4734159850210b2042c08500f9050e3b98c6f133a2f9a099c501193204cc3ab410b8ce61f1c20682eb0cda19a41868baf01aa061c08541358c921c52099c54b0b6904be222821a80130024463403d855a17242ea914c801700f4005409f807a027a085c03d09f9041601e84e081d700f429e40e3807a0a52068c03d21ad029e2d4800901d501a61828068813b15f41a98e590bd20ee2046c491002500de085869e80531de45ba402596b625bc23e8c58803b28ac11082331f3500668178114801f04bc16f803b00f2003c70b86e70042013432e867b014e027400c801d08ee125c393869b0f650076373908301c602bc055803b045a12740ed8357214e009c0aa845f00ba009200cc03b001e008416f8e170cba0274399400f80f200ec09782df026a0a6c0149073003a006400f804b001e16ac0be811f006e1a64046403780761e4401b83cb073a0f5462281a712d5003e01d8135053641cc025801d103200a40998079025e003c1ce810502862174084842301a1050e09f9014820b04bc7988f171ac23cb442e81d716f2108c082400f807604d414d9073009601e4007808d9e62080478b400f807604d414d90730096007440c8029026601e4097800f155e0234309400f825e047c0078fad0aea2b940eb8c48801f04bc08f856b10ba151c0848c7b05de003c1c68422801f13940fa8fab1dda400c8078ffb03ae003a09ac2df064a0992099c29b004200a45fc412f85be19e4097831f053604cc344802120e6012c03c82011ea604c478b413380f22c9c09782df0cf20f8409982071c9e32640928b988267152c03c82070b7a3a12097c2df0cf20f847be831f053604bc839804b02623cc2097c2df0cf20f842e64121916a01e2042c56f0109018603082ba815b1d0c06940a9a032153480140a18826223203fc7730c9501ce04890a480db2b94496807f148900f601e85b3007a01b4037c761076101b6447806d007a017c46b406d8f4e1be4343883310c601b44068e1300f101b601e806f00da2ebc41381cb0202034c03d88ab0fd2100c453407183a201e201ec03d01421fb405481a5112900f605688d3007a04843c6403d91d219dc037807300e204bc0998d590bba236c01e88c90922)) (q (ReplayFast.packedGroup 6 0x4ee0048cf4826f00241ca413580123142094c0090dbd047e00486e08233002415e41178012054a087c00906e5043600489de8207002466240ed801238a2075c0091c0103a600488ea81cb002465240e380122dc206fc00917ad035e0048c2681ab00245ab40d3801229ca068c0091875033e0048c528197002462240c98012268a063c00919f102b60048a34814b002455540a38012337a050c00919fd02460048c56810b002465440838012338a03ec009178901ee0048bfa80df0024542406b801231ea02fc009167101760048ba480b7002455340578332339201fc87700b500f654f828f183d00465f582f11721002606380090056034c0e5805d0109002631181e1018e0024008803f0b521af40e5877300ba00f40e382af16c6151403d805e807f031c0088009007e14440568057039636143b98165163900fe32380090ee6017401f83c115721e9c354859f14c60f8c710403f80121dcc02e876115520bda008c0090ee601743c1806b00222c143c74011807e0f3c00480c700ba0042035c03f079e0024063805d00f201ac008c07b00de22bc3d386f9002101ae03581f114a901ae3c1805d22d21dcc035403f801200fc063406b8b3e1e3a01fc05d115e1e9c3c185fb0ee61be4035401180ba01f40088487007d01be5b1807903e231d2035c0d30396059c2a7400980120244311861d00d50026041802b0012024455480790bf6028403787a70df2153c2ea8647154a386c58f40a180ba02843d386270c22112a050c64f1552269450c8c7c8123020c00480c700f600ac02b862318fa269441b81e08107031c06981cb0012017403e80570ec218943d386f9175e2e9a004c00900ba2ae43d386f900f201f404182bb03a2230a041c083018e040405a818c8013031c035800901a6072c041805d15721e9c37c864502ce034c0e5807d179e0ab2041c083005201aa041c091018e01ec011802b0b4e017403c807d08ea36141a9813b08620ebc8458083098e135c6f7803b074a11e4605821115050246063807d00ba034c0e58ab90f4e1be40488cc30169024603e805d018e034c0e58c4f014600f2041c05d15721e9c3ae80a505da1bd202dc55f061a301201fcac113250086010865705c200fc132803b0042195c170803f04ba1954116830905e609ac8ae816d0636035440580e901a100fe01082e100b60a640108029012200ec12182d700760324169803f22fa45fc160813105a100fe19581b700460a4400184e3136200fc90283cb07f20c5c04182f506f60c8427b804704ea04645f3405b8cae062c64381788043016c010865505c20c6c01d816080b704a4170830900b60a2400380a105c209440cb8178814308b4179826d21b602842718fe107f2052407140a1805602445958d9b01c9016e02d8029045a0584187816d048e0bcc13582d7101603545da832b03720c248a5858907f215a4068836d04d21c5c076870e80b701ec02d8007061e05b4179880b0b7a15e42c4405b9f9e0f1470783a70afa0b2a014c02900f6231c2d480fd00b61af40698695014d016e01487e70676231c045803b04a2016a014c67b005200ec34190a513ea012c13b4029805203f4499405b92fe19ec170816d05e6202c0ac8bb522ee37ba014c0fd00520a6402d85e70bde08e405080c91bde122c1c291770ab903267f0827c81430cc42d1405b85320a6c3f382e100b609540bc80c9107a02842d140c985c2016c12a81790046051c12980fd005211e4247811f19da31ec67c83fb18a5030e38f8a0c8177180486140a580ba1f2a04fc5ab00b5022e1718c2a803300641f5408980322cc2043c019044901de00c89ba80e7006419a406180321c8202dc01916f1016600c81c4807300643334035803217e2015c02b0926004c162802b092600d41a882031cce043c65080f520e623c201bc6b71e06076201ac02b0926004c1a88035058a328201ac02b1cce2d8422384930e1a02ec721402b804600ac01a803700b2361402e8039043211e431287a70df2037c08080a503da07843fd87ff1651016601a8037029a2dac01582b10c6a008c324835101ae428c6fe87a70b32040a01cc5a700560d441e987c5019217d45cb4037806a00ac4d181a719bd00d601a865d09d500d6356869700a2123c0c9802b8b620d44101802b084600d403b82cb07421394262403586a200ac1e684e501ae00e4170817d012210ec21184790046368401a814d006e1e9c3d787a90eba190402c81350b32114a02ccb0f00b22e0201acda100461b84045803517ce210c1378b891c0e338a01ac64909aa04d45808bd7113e2a12015c05b003200d40158351040636142d383630f56188407a82cb0dce070409485f908ba23c202dc0d709ca0b2c02d85ab03c63eac06386f080b70d4410182cb1ef6043c07a90730ef500e617f80ca806b0d4401c806107ea0c54557839b03ee043c23c810d084a00d403982e300b501ce6d080c71c1a03ac66f4061820216ac03040398202024401c80618b32169c6d080230c92031c030808a8073043c0868075006a0c5438582b306a201cc01c82ff06c6145c2f18311018e117a039c019012205cc272847902e201d41a8820300e6195404385f9066e0d8c28b83f11b4238342de80c7084a07d41b980eb04de3e3a043c1710112024403a83510406139431081a11b0a) (ReplayFast.packedGroup 6 0x1e004800302ba179c592865700a2045400985ef073a0e5c01d846907ee34f400386d9219643cc2df8048800f002432c8679000e0c6c0ca83ca800719640288489001219640ef802300261254272805105a204c41608d9900b6001c88d800280b7196421583cb017e103c20b91e7103501460048493002500fe004805100be01bc03583e70ee615a402d856d00ba01c42cc865d0b5241bc1e4878308f217a403685570aa61194336863d067a343c01f40718ad2014402f806f00b615b402e806b00e2119c1ad884c80e31dcc036c1cb00da0aaa037c56900be1dcc028805300ba01ac0eb806d035e302a036c06d180a30a47468b4680db08a463e80eb16c501ae57f8ad9164603ac55d405f801201442b4805f00b6124c24f405f801215b4089805d835e306a02dccf7183e32640758b9880a7002430f83c90cba127c28888b106fe158a028cb0f182e33846468b87054e0bac09280c304161b3a023cf7f203611bc80b404391b2200423787448067132423d86f5203500b607c8b46805311c464c40278012004c17f89c91122323200fc12719b628741e18b82802f19246058c1313e22cfc1118c14801b00240098376801301ac0048017001a03a419d400d803e0034004806b002e05441678028803f003408c4017804603b401680e303c200b4072801709ae028200bc64901761d6c06385b7019d0026050802700f6002400f82e303c2003400b810d2152060c3e440278046135c0724009805a0524094802703c2032403d80090bfa040c2ab85432132058c056402d805601aa013c00d01ad007e066800d8046007c0f080e5001a028426b8100803f01ac07f800d80d600ac011800d018e017c00f81e1004e0024286860102a6040c016401f818e054c041810303c218042ab90c3003e19ac3ad83b51c0a0212016c5430142039402e844309fd00a6011808309ca379a00fc09101a2032c06a82c900f90036016806b013e003401485a90276043c00f90a700d60d5c063850f0056017c081836702b615a41c5855900661e0200fc00d00d600a408785bd005604ec0ad801f004500ce0f0860100d61114174854e805b16f404f800d005201ac015813b021e008c02f80c700d6056c041801f025e0ebc053401f80be010a006c09f00d60d5c0068569003e19ec24780b5085211144fa86d6803f04ec006809f00d60d5c2b4810f0b7a00ac09a815b00b611942898046801b043c2de800d00d604ec0ad809f005a00cc00f802b0cf6123c05a8051129d007e035802b026a011c035802b003e04bc04b80af09c500ce03a806b005604d404f835710ce0e1c1c5806f00a600cc018801f177206c410e402d801a01ac0158135013e0d5c036802d070e0e2c0378053088a0f4a029c053027501be21489d70f6901b6035802b013e14dc02d80b7011201b202dc13b218a01ac015813500a7056c023c0230087031c1e5808309ca054c81c8e1f0ce20ed4048402d80d600ac09d80c70a1e00b4052806f01a602cc011402d827601ac04f80c70a1e00340158135005a164c3c686530086011c0f080710475011e035809f018e04ec015813506ae08dc0608db71f660f7420a4043818e01ac01581350b261e343298ed5047a3b8c0fe8078805b0d5c28e8449042608540168ed51dea3bdc023822f06460d1c771872323b206f4874810501ce13bc77d840906d611cc0958816805b0d5c28e8449046608c47d98fb71f46010c19191d9037a0d1c39190e9020a039c0168fc10aa213bc7e2402d8892123c1cd84ed02563ef47e28f5f08e603da006c06b005604d404f83570276031c2de810f0a1e388c0168053001a11947e385f506c60f340a4809b0d4a016c1198efc80a701ac01590c501463f9c0de8053078e044406740a3a06201ac01580a3078e40ec060811107a228e482040c1829a01aa051c06b0056030405780bf0f0e3f4c0518a3911fe044477e823101a5028e37383a6805b01ac1ab810f0b7a40c401583c5207600b48628155082241041e880ce805b01ac1ab810f0b7a003458b846501be123c1c68363037a00b409b409f8142191404f856b03c2002403580a300f20d7c0a6c02b019d02de24780b6828702f4858411f8c2a20fc4f1406b83c201ac03d814d133a039208bc2e1007102e67758f9502d23caa056c0b90159038e25a80ce818b1adc2288158814f1a2c050408d82c24022036c1cb011a040c1308143026a052403640298cf6027c01482df077a029c0878b3c8053027c014808d0b7a098408a810f05963cca04fc0e30afe15ac062809f021e16f471240c58ad604ec004808d023e0312071c009025201e409d808d06d20782062c50b0189037e0aa86ed0062007c0e640c580b637dc0f0408581c601bc04280c501bd040604680c900f612a4072408d820202340c6410182020b840bb90a501fa45fc01d82fc81df0c7c01c80dd04aa05fa046c08d0202045c85288d501de00a486f408d811a0b2a08bc08d022d05960988f7682c3403c2518f9480db1adc03641598bfa0eca075c483099a0bac163408381d6020c264808482a712c425a80ca81ff02342904041808203fa097c34f025d05462d48208829b12cc0114149829a00ac0a4414d819e130c064414980d613040644147840e38d2004c00919d901b6004806c802f002400b400d801200320a1c00903a5))) (q (q (ReplayFast.packedGroup 6 0xa3406c804f00160084801400b87fe002c846406b88da032a002c005009701a40504005800a404c8418143008e01dc80b807900e23f34035804b00de402c2c68cfa80d700148099083028601dc023901700f201c47e6806b00de402c14983c30b1a2e7a056c06d00ad01c67ec8b370d722cec02681bf202a01b40f3406f88321f42035c0052026011c80b806b0b5e01ba002c005193201c467b4005800a01e40af80a5166e1b9c35c400591b2131c0569015000a02dc4f380cf80f207c45d3400587023fe4433900b02aa01b41c3838f0c16004c73f9089000902b62de854b202d011e0a187c080833fcc02380b2803b010400e80ad1fa9010600e80ad1f4a3fc47f980411dc903365148078813b0fa4028403f8cbe1272000c001007d00b6000802c802f000400b403d800200f2004c09d0011032e000819081930a5c00440c780021afa061c0010865030600084ce8177000427440b980021a3205bc001060902d600082e6816700044e440b180020efa057c001140902b600089f8814f000416d40a58002215a051c4a10011028624f8008813f1254004409ba0de002204bc677001102463188008811b18bc00440898c5a0022042c61f0011020e249800880ff0004602407d80020bfa03dc001183501de00082a280eb000456d406f8002308a035c001183d01a62bd800880cb00045a3406380020a7a030c3c90011017e1dc800880bb0edc00440518002305a025c001185101260008c20808b000455f40378c8a18040f8810a8043000403440198002302a00ac8930011004e00980151cf9004e009900d027204fc7bb86c51e55004e004801300760e5c249801902ca3cac02588691b32045483980f31a1602bc07a908300ba008a00cc0090002124c009803b0d8a45fc79581750172016c0d78272802b018c09e8a510d023caa009c009092a403409f8f2b0d0204e47bb400f80020b12003cda915fa3042001c377000300240308003054e000402880fd0ee6006403c801308f206340248bd308b200844c14003800601ea000c07b00ea0004001c01900bd00060048645002600541ce80490d1200ec0288019022a01841538003031a0004003800f07be0f6c3ed8f09024a260a007c00901fa0064030805112d211f461c40038012191400780130092014407e8773003218dc0018061031a00dc1a5806e806f00640308e8d0089005601b80150093002407e805118de006403b40158012003c00c804900a2045403c80130c6e000c33c818d002a072c03e83bd0012014400c818d00d603f43b9806100ca1ada03ec0090026003c31b800303c6094c08d407b801203f400c806100a2264c646847d170d01d600480fd0032018402889a5174e11f4653405f834e2502022c983192a14a461c40378012014400780190161001e00c85a7000d006600480fd00120b84009800f0c6e000c03080510cf21dcc00c821f00be383401b80450c962f2a01bc0090026003c31b8003003219e43c1805f05c2087c706806100a21dcc08480368033014403080190ea219a403a8b630212465459a4075801201e403080190ea219a47098013001e18dc00180510cf201d403d8bb114f101ee6c8806080eb01e40308019054e01d403d81090682008464a407b80f2018400c87510cd201442138c70803301443b9807500fa01ec03f8c710106021400c8061054e018403c81d700a2201463b401980120144631812518e20b8433c833d07a20f6c0ef80190012018403c81d7001e004c31b8f551d6e00ec1e283a681070024028877300ea01f403d807f18e2318c092806100f2075c009800f0c6e0e740fc915701063d741038e48810700240288082810b01443b9807500fa01ec03f8c7118de318c092806100f2075c042800900f2004c00786371eae1a2446081a2810b0024028807b01070b8433c801880ff018403e82a700f204244f18341192901f6030805116c604244f18b6e80f70024009800f0c6e000c33c8bb100a21dcc030807d00f629e408489e3150501f60308051179604244f18bd480f701e403081d100ea1694028807e80eb01443b980611866042403a89e3187101d60308b5500a230cc0848d48808b01840288044800f0024009800f0c6e000c003406b8012193c2ea85d300c226d4009406580121664009800f0c6e000c33c8117189e001e08d868f000d008600487510cd2018415c8643002611e409284de801f0084028818d00f201ec004802100a2045403e8f29002603f403a811d08e63cbc841806507420e5c373800f00d60b5478b407b8012004c0108051022a03f403d8075087a11e43b984550ea2190c33c8f05028a0f8409681ff05be1da478b407d8012004c0108051022a0e341c58e39040e3cc203dc00901fa0144637802100ef069c4bb4075801201d407e81a7191901d6010898280e3133466c406f9c1a00da036c57d001101ae00487a316490086004802100d60b8433c8319063e09fc15080dd11cd0086004806b05c219e401080ef11cd01ae004867905c20c6485e831e80c3002407e8b0f15fe2b2c55d841b1645017e0048679004201da02ec3c70119016e0838b0e8093002400986370cca001a00ac0150402051a003c00300c2001c0288115110201e2003c0510319000e00480510026008c24a84e500060454003832b119e0b0434288490d65) (ReplayFast.packedGroup 5 0x4c004838902410056009804b002a002200bc013009600240038c9901963f742a680159fae0e242de88b5177e3f7a009c00700c5003601e80788013012c00a80088017001c0f18063011e032c7cd40098026007c0038063000a005c0368009001600342de820d00f200f42728fda802f007c00b8079000e078c0318071004e0d547d58f9b008e21cc01e402781862e443e7807a803f001c031801f02aa431403c8a29071e2ff200fc41f083a02dc0038063003e01b404d805f0cba17a42348383116a01da00fc005000e01c40f1817b03b2029c3f882eb09e63fba00bc00703c6001403184f30fe23e9c0358f9a801b11b40274007800e003400b80bf018204ac03c8bfd116a01b46004017802e0034003804b00e2230409691570d0200c405e80b902aa171400f89e71a7e02ec0a0401f841e01440574017a2b2003647880078096001c05c80a501320034008803b000e0384060804b0dda0e3c1c4809b0082031a008c071005a3dc43638feb00523fb2006c03b000e030405c809900960294362917f025605d42c0803101620554363899a800f001c04b804d073e141a003c04d00da15a4025807100221dcc00380790fde00da003c04d07320e7c037804d002200141cf8013071e01b40258007001a13940118027161e005c00f80431919009e279803310023262006c04b0b79001e2d5802b00221dcc002804d073e004c1cc806d001a012c03886c500ae022401c825d0ece01f41d7800700ee222c27c80b4800f16b40238023000e009a01cc5e70b56092c01c40578b56012c02e865502460fc402c920700ae0ce401a4057800a01c407d85d10256008c0ce8fe91a7e1144637803318c500ae00685eb00ba197432f80f0802300140268399071e0034025802b0846002c362807d0b7a0042026c0cd001b013412c804b001a026c02083830146001483a868902be432c8418133041a03242418c988083028c002805f0bd217ac04d865d0396012c0388645074611a417483d310ce16f43058c010102055c0aa8961017e02dc095804100ae0a4c06286f4801b013403681e7037e003432e865f07750036026800d20e500b605780bb03e200b2037c5ab07ed00361cc805d0bd60f4c1cf80db0116141c006401180ee01c4037829300223e940eb80ac802302bc05985af08d601b4008814f173d01be7f9806f1efd01de5df80bb1fe500de0a5807900ee075c01b40778c8a052c03b803780f600dc5c840778d860a142858b1a80e3012c0678cf680df11c40594051835a066c2aa8bde809f13cc646400b8016004c02589392006001427a8af70b821a4c803400b800a13e403c8fd700a2)) (q (ReplayFast.packedGroup 4 0xfc2005c001025a00c40179157017a0014004865f01f6456405f8bff2052023401a800722fe1a040ef85110b86002c32e8c010315002e018801b000202f405f8bff015640a48ec8093010e07942c0801c800f0004096803122ae02f40028009011a456405f8bff01f61a0400185c500e6001a004c001025a00c48ab80bf017a4564340800300c202142e28155000f08340578e79027a3c9a001c6890003001c002800300120214000808300d2014c03080790016197c00688b511f20944615400d80c6078c3f8809d1f3500060d78000801700ec01f8f968003019400480070016000403c400b80d2256c00c4009800e001404180090016003400c807f00ca004403a841b008900465ee8064801b001c00481af00170014041877318de01e4009805b00161a4c08f4009800e002400680790022004e64c81f116d1004626b8022801b3244005c00501062c3c63787730ef22e2a004c00900f206bc03281f1009100262668c99055601e2001c003000f027c002c007000a028c03681e300120e7c009834c800b004c0048007000a00340368387073e078c03c800b00223e9c238846d12a2019c7d5401186e20152006c0050096002400b801506ce11b400680210e7a011c0ce8010801b004c0258007015200347ed4015802a007c0129004803f) (q (ReplayFast.packedGroup 1 0x2fc07d803117fe024401a8003017214cc1a64007800204b40189157017e006c05580bd000a002432e865f03be001c2e1842b001602542b0837f1a5e) (ReplayFast.packedGroup 0 0x1e00048ab812d22b2001c00280012052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31511 : (runProg 6 (evenMask 217) (s31511,get4 s31511 0) p31511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h19 h28 h30 h56 h64 h76 h80 h84 h90 h91 h93 h100 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u83 := (R u19 Z917 19)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u19 (R u7 (R u1 Z100 1) 7) 19)
  have good : Claims4 f s31511 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4171 u84 84),(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨(R u19 Z974 19),(R (R Z5148 u84 84) u107 107),(R u19 Z974 19),(R u19 Z974 19)⟩,⟨(R u7 Z1987 7),Z5601,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6628,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z268,(R (R (R Z4412 u56 56) u93 93) u120 120),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R (R Z5790 u107 107) u109 109),Z2248,Z2248⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4915 u84 84),Z440,Z440⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5388 u90 90) u107 107),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2502 u80 80) u110 110),Z5878,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3570,Z7039,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5023 u107 107),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u100 Z1847 100),(R Z5488 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2722,Z6208,Z2722,Z2722⟩,⟨Z3786,Z7258,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4279 u90 90) u107 107),Z7779,(R u65 Z24 65)⟩,⟨Z1049,(R Z5176 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5646 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6708,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4559 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2308,(R (R Z5812 u107 107) u117 117),Z2308,Z2308⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4943 u90 90) u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1659,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1659,Z1659⟩,⟨Z2564,Z5988,Z2564,Z2564⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5053 u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1864 100),(R (R Z5504 u91 91) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2789 62),Z6284,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,Z7520,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4328 u91 91),Z7848,(R u1 Z41 1)⟩,⟨Z1103,(R Z5201 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z5733,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3123,Z6744,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u19 Z1359 19),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u19 Z1359 19),(R u19 Z1359 19)⟩,⟨(R u62 Z2367 62),(R (R Z5831 u109 109) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,Z6920,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1729,(R Z5437 u91 91),Z1729,Z1729⟩,⟨Z2610,Z6040,Z2610,Z2610⟩,⟨Z3689,Z7163,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R Z5538 u93 93) u117 117),Z1897,Z1897⟩,⟨(R (R Z2874 u117 117) u120 120),Z6468,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3878,Z7563,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R (R Z5231 u93 93) u117 117),Z1126,Z1126⟩,⟨(R Z2183 u110 110),(R (R Z5757 u107 107) u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3204 126),Z6801,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4707 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R Z5366 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2425,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2425,Z2425⟩,⟨Z3519,Z6990,Z3519,Z3519⟩⟩,⟨⟨Z652,(R Z5004 u109 109),Z652,Z652⟩,⟨Z1757,(R (R Z5469 u91 91) u117 117),Z1757,Z1757⟩,⟨(R Z2662 u83 83),(R Z6130 u28 28),(R Z2662 u83 83),(R Z2662 u83 83)⟩,⟨Z3738,Z7227,Z3738,Z3738⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1948,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),Z1948,Z1948⟩,⟨(R u121 Z2950 121),(R Z6544 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4086 u107 107),Z7708,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4186 u84 84) u127 127),(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨Z982,(R (R Z5153 u84 84) u117 117),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5618 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6648,Z3018,Z3018⟩⟩,⟨⟨Z288,(R Z4434 u107 107),Z288,Z288⟩,⟨(R Z1177 u83 83),(R Z5287 u109 109),(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨(R u12 Z2255 12),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3322,Z6865,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z456 12),(R Z4921 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1606,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1606,Z1606⟩,⟨Z2507,Z5906,Z2507,Z2507⟩,⟨Z3579,Z7048,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R Z5031 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1851 100),(R Z5492 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2731,Z6224,Z2731,Z2731⟩,⟨Z3803,Z7279,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4286 u90 90),Z7788,(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6715,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4586 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,(R (R Z5816 u107 107) u127 127),Z2318,Z2318⟩,⟨Z3380,Z6894,Z3380,Z3380⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4947 u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1677 1),(R (R (R Z5422 u91 91) u93 93) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2581,Z6000,Z2581,Z2581⟩,⟨Z3642,(R Z7130 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z5059 u84 84) u93 93),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u100 Z1868 100),(R (R Z5508 u91 91) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2816 126),Z6368,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,(R Z7527 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4334 u91 91) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5208 u91 91) u93 93),Z1109,Z1109⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6750,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2402,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2402,Z2402⟩,⟨Z3452,Z6928,Z3452,Z3452⟩⟩,⟨⟨Z606,(R (R Z4971 u93 93) u109 109),Z606,Z606⟩,⟨(R u100 Z1740 100),(R Z5441 u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2619,Z6068,Z2619,Z2619⟩,⟨Z3707,Z7169,Z3707,Z3707⟩⟩,⟨⟨(R Z859 u83 83),(R (R Z5086 u84 84) u90 90),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5547 u93 93) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6484,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3882,(R Z7633 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4366 u91 91) u127 127),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),(R Z5762 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3228,Z6805,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4723 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R Z5374 u90 90) u109 109),Z1557,Z1557⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5858 u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3534,(R Z6995 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z657,(R (R Z5009 u56 56) u120 120),Z657,Z657⟩,⟨Z1779,(R (R Z5474 u91 91) u107 107),Z1779,Z1779⟩,⟨Z2666,Z6144,Z2666,Z2666⟩,⟨Z3754,Z7241,Z3754,Z3754⟩⟩,⟨⟨(R Z915 u90 90),(R Z5116 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1954,(R (R Z5571 u93 93) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4111 u56 56) u120 120),(R Z7733 u28 28),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4254 u90 90) u91 91),(R Z7761 u28 28),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2010 71),(R (R Z5631 u109 109) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,Z4462,Z293,Z293⟩,⟨Z1203,(R Z5294 u117 117),Z1203,Z1203⟩,⟨Z2280,(R (R Z5801 u107 107) u127 127),Z2280,Z2280⟩,⟨Z3327,Z6878,Z3327,Z3327⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4928 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1639,(R (R Z5402 u90 90) u127 127),Z1639,Z1639⟩,⟨(R u121 Z2535 121),Z5942,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7058 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1856 100),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2740,Z6248,Z2740,Z2740⟩,⟨Z3821,Z7292,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4302 u56 56) u90 90) u120 120),Z7817,(R u65 Z32 65)⟩,⟨Z1079,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z5713 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3105,Z6731,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5319 u90 90) u91 91) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2351 62),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z4952 u91 91) u93 93),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u65 Z1698 65),(R (R Z5426 u91 91) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2586,Z6016,Z2586,Z2586⟩,⟨Z3649,(R Z7135 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5065 u84 84) u109 109),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1876,(R Z5514 u93 93),Z1876,Z1876⟩,⟨Z2837,Z6384,Z2837,Z2837⟩,⟨Z3864,Z7535,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4340 u91 91) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5216 u91 91),Z1114,Z1114⟩,⟨Z2151,(R Z5748 u117 117),Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z6755,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4662 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1458,(R (R Z5343 u90 90) u107 107),Z1458,Z1458⟩,⟨Z2409,(R (R Z5840 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3488,Z6953,Z3488,Z3488⟩⟩,⟨⟨Z620,(R (R Z4978 u93 93) u127 127),Z620,Z620⟩,⟨(R u100 Z1749 100),(R Z5459 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u19 Z2629 19),Z6092,(R u19 Z2629 19),(R u19 Z2629 19)⟩,⟨Z3715,Z7204,Z3715,Z3715⟩⟩,⟨⟨Z875,(R (R Z5092 u84 84) u91 91),Z875,Z875⟩,⟨Z1925,(R (R Z5552 u93 93) u107 107),Z1925,Z1925⟩,⟨(R u57 Z2942 57),Z6504,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3915 u91 91),Z7685,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4388 u93 93) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u19 (R u7 Z1141 7) 19),(R (R Z5265 u56 56) u120 120),(R u19 (R u7 Z1141 7) 19),(R u19 (R u7 Z1141 7) 19)⟩,⟨Z2198,(R (R Z5776 u56 56) u120 120),Z2198,Z2198⟩,⟨(R Z3232 u64 64),Z6835,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4730 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5380 u90 90),Z1566,Z1566⟩,⟨Z2454,(R Z5862 u127 127),Z2454,Z2454⟩,⟨Z3548,Z7003,Z3548,Z3548⟩⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5479 u91 91) u107 107),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2681,Z6168,Z2681,Z2681⟩,⟨Z3762,(R Z7248 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u19 Z926 19),(R Z5120 u84 84),(R u19 Z926 19),(R u19 Z926 19)⟩,⟨(R Z1971 u110 110),(R (R Z5577 u93 93) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4124 u84 84),(R Z7739 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4264 u90 90),(R Z7766 u28 28),(R u65 Z20 65)⟩,⟨Z1038,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5637 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z6684,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z297,(R (R Z4543 u56 56) u120 120),Z297,Z297⟩,⟨Z1210,(R Z5299 u117 117),Z1210,Z1210⟩,⟨Z2297,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2297,Z2297⟩,⟨Z3339,Z6884,Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4937 u90 90) u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1655 u80 80),(R (R Z5407 u90 90) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),Z5964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z7088,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R Z5047 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1860 100),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2772,Z6264,Z2772,Z2772⟩,⟨Z3830,Z7510,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4310 u90 90) u127 127),Z7841,(R u1 Z36 1)⟩,⟨Z1089,(R (R Z5194 u90 90) u93 93),Z1089,Z1089⟩,⟨(R Z2080 u120 120),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3118,(R Z6738 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z328 71),(R Z4603 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z4958 u91 91) u109 109),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨(R u65 Z1704 65),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,Z6029,Z2602,Z2602⟩,⟨Z3666,Z7154,Z3666,Z3666⟩⟩,⟨⟨(R u19 (R u1 Z823 1) 19),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u19 (R u1 Z823 1) 19),(R u19 (R u1 Z823 1) 19)⟩,⟨Z1888,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6400,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3874,Z7558,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4350 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R Z5222 u93 93),Z1121,Z1121⟩,⟨Z2162,(R (R Z5753 u107 107) u109 109),Z2162,Z2162⟩,⟨(R u126 Z3199 126),Z6775,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4698 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,(R (R Z5844 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4988 u56 56) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1753 100),(R (R Z5463 u91 91) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2634,Z6108,Z2634,Z2634⟩,⟨Z3722,Z7211,Z3722,Z3722⟩⟩,⟨⟨Z882,(R (R (R Z5098 u84 84) u91 91) u117 117),Z882,Z882⟩,⟨Z1931,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4064 u91 91),(R Z7693 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4402 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u19 (R u7 Z1148 7) 19),(R (R Z5274 u56 56) u120 120),(R u19 (R u7 Z1148 7) 19),(R u19 (R u7 Z1148 7) 19)⟩,⟨Z2242,(R (R Z5785 u117 117) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4908 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1577,(R (R Z5384 u90 90) u107 107),Z1577,Z1577⟩,⟨(R u16 Z2472 16),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3564,Z7023,Z3564,Z3564⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5019,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1803,(R (R Z5483 u91 91) u109 109),Z1803,Z1803⟩,⟨(R u100 Z2695 100),Z6192,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3778,(R Z7253 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u19 (R Z942 u3 3) 19),(R (R Z5126 u84 84) u127 127),(R u19 (R Z942 u3 3) 19),(R u19 (R Z942 u3 3) 19)⟩,⟨Z1977,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6600,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4138 u84 84),(R Z7744 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7751 u28 28),(R u1 Z5 1)⟩,⟨(R u19 Z976 19),(R (R Z5149 u84 84) u109 109),(R u19 Z976 19),(R u19 Z976 19)⟩,⟨(R u7 Z1990 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,(R (R Z4418 u93 93) u127 127),Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2249 12),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z450,(R Z4916 u84 84),Z450,Z450⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u110 110),Z5886,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u100 Z1848 100),(R Z5489 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2723,Z6212,Z2723,Z2723⟩,⟨Z3789,Z7261,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4280 u90 90) u107 107),Z7780,(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R (R Z5179 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2024,(R (R (R Z5647 u56 56) u117 117) u120 120),Z2024,Z2024⟩,⟨Z3071,Z6709,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5308 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4944 u90 90) u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R Z5990 u28 28),Z2570,Z2570⟩,⟨Z3632,Z7124,Z3632,Z3632⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R (R Z5054 u56 56) u120 120),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R u100 Z1865 100),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2790 62),Z6292,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,Z7521,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u91 91),Z7849,(R u1 Z42 1)⟩,⟨Z1105,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R (R Z5735 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,Z6745,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4618 u107 107) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5332 u90 90) u93 93) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,(R Z6922 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R (R Z4965 u91 91) u127 127),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R Z1734 u36 36),(R Z5438 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2611,Z6048,Z2611,Z2611⟩,⟨Z3690,Z7164,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1898,Z1898⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6472,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3879,Z7564,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4359 u56 56) u91 91) u120 120),Z141,Z141⟩,⟨Z1127,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1127,Z1127⟩,⟨(R Z2185 u110 110),(R (R (R Z5758 u56 56) u107 107) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3206 126),Z6802,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,(R Z5852 u127 127),Z2427,Z2427⟩,⟨Z3521,Z6991,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z653 16),Z5005,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1758,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1758,Z1758⟩,⟨(R Z2663 u83 83),(R Z6131 u28 28),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3739,Z7237,Z3739,Z3739⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1949,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1949,Z1949⟩,⟨(R u121 Z2951 121),(R Z6548 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4088 u107 107),Z7715,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4224 u109 109),(R Z7755 u28 28),(R u1 Z13 1)⟩,⟨Z983,(R (R (R Z5154 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R u7 Z1996 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z6652,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z289,(R Z4436 u107 107),Z289,Z289⟩,⟨Z1182,(R (R Z5288 u109 109) u117 117),Z1182,Z1182⟩,⟨(R u12 Z2258 12),(R Z5796 u107 107),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3324,Z6866,Z3324,Z3324⟩⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R u16 Z1614 16),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2509 57),Z5910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1852 100),(R (R Z5493 u91 91) u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2732,Z6228,Z2732,Z2732⟩,⟨Z3806,Z7287,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4288 u90 90),Z7791,(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5186 u84 84) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R Z5652 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6720,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4590 u107 107) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R Z5312 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2319,(R Z5817 u109 109),Z2319,Z2319⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1678 1),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2582,Z6004,Z2582,Z2582⟩,⟨Z3644,(R Z7132 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5060 u84 84),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u100 Z1869 100),(R Z5511 u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2818 126),Z6372,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,(R Z7528 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4336 u91 91) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,(R Z5209 u91 91),Z1110,Z1110⟩,⟨Z2141,(R (R Z5744 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6752,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4646 u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2404,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2404,Z2404⟩,⟨Z3454,Z6930,Z3454,Z3454⟩⟩,⟨⟨Z609,(R Z4973 u93 93),Z609,Z609⟩,⟨Z1743,(R (R Z5442 u91 91) u127 127),Z1743,Z1743⟩,⟨(R u19 Z2620 19),Z6076,(R u19 Z2620 19),(R u19 Z2620 19)⟩,⟨Z3708,Z7170,Z3708,Z3708⟩⟩,⟨⟨Z864,(R (R (R Z5088 u84 84) u91 91) u93 93),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5548 u56 56) u93 93) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6492,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3883,Z7641,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4371 u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u19 (R u7 Z1135 7) 19),(R (R Z5244 u56 56) u120 120),(R u19 (R u7 Z1135 7) 19),(R u19 (R u7 Z1135 7) 19)⟩,⟨Z2191,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2191,Z2191⟩,⟨Z3229,Z6825,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4724 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R Z5376 u90 90),Z1560,Z1560⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5859 u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3545,(R Z6996 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z659,Z5010,Z659,Z659⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5475 u91 91) u107 107),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2668,Z6148,Z2668,Z2668⟩,⟨Z3756,Z7243,Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5117 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4112 u56 56) u120 120),(R Z7734 u28 28),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4255 u90 90) u91 91),(R Z7763 u28 28),(R u1 Z17 1)⟩,⟨Z1023,(R (R Z5167 u84 84) u109 109),Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z5632,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z6668,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R Z4466 u127 127),Z294,Z294⟩,⟨(R Z1205 u56 56),(R (R Z5295 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u100 Z2282 100),(R (R Z5803 u107 107) u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3328,Z6880,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u76 76),(R Z4929 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1643,(R (R Z5404 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u121 Z2541 121),Z5950,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7061,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5039 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),(R Z5497 u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2741,Z6252,Z2741,Z2741⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7830,(R u65 Z33 65)⟩,⟨Z1082,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1082,Z1082⟩,⟨(R u100 Z2069 100),(R (R Z5714 u56 56) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3106,Z6732,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5320 u90 90) u91 91),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R u62 Z2354 62),(R Z5821 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z548 12),(R Z4953 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1700 65),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,Z6020,Z2590,Z2590⟩,⟨Z3651,(R Z7136 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z811,(R Z5066 u84 84),Z811,Z811⟩,⟨Z1877,(R Z5515 u93 93),Z1877,Z1877⟩,⟨Z2839,Z6388,Z2839,Z2839⟩,⟨Z3866,Z7545,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R Z5218 u91 91) u117 117),Z1115,Z1115⟩,⟨Z2157,(R (R Z5750 u56 56) u120 120),Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6760,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4663 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1459,(R Z5345 u90 90),Z1459,Z1459⟩,⟨Z2411,Z5841,Z2411,Z2411⟩,⟨Z3498,Z6957,Z3498,Z3498⟩⟩,⟨⟨Z621,Z4981,Z621,Z621⟩,⟨(R u100 Z1750 100),(R (R Z5460 u91 91) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u19 Z2631 19),Z6100,(R u19 Z2631 19),(R u19 Z2631 19)⟩,⟨Z3716,(R Z7205 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z877,(R (R (R Z5094 u84 84) u91 91) u109 109),Z877,Z877⟩,⟨Z1926,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1926,Z1926⟩,⟨(R u57 Z2943 57),Z6508,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4052 u84 84),Z7687,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4390 u93 93) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨(R Z3233 u64 64),Z6836,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,(R (R Z5381 u90 90) u127 127),Z1568,Z1568⟩,⟨Z2459,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2459,Z2459⟩,⟨Z3550,Z7012,Z3550,Z3550⟩⟩,⟨⟨Z695,Z5015,Z695,Z695⟩,⟨(R Z1791 u3 3),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6172,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩,⟨Z3763,(R Z7250 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u19 Z935 19),(R Z5121 u84 84),(R u19 Z935 19),(R u19 Z935 19)⟩,⟨(R Z1974 u110 110),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2960 121),Z6588,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7740 u28 28),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4274 u90 90),(R Z7767 u28 28),(R u65 Z21 65)⟩,⟨Z1044,(R Z5172 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6688,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z298,(R Z4554 u107 107),Z298,Z298⟩,⟨Z1222,(R (R Z5300 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2299,(R Z5809 u107 107),Z2299,Z2299⟩,⟨Z3341,Z6885,Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4939 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1656 u80 80),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2556 u117 117),Z5968,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z7091,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5048 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1861 100),(R Z5501 u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u62 Z2777 62),Z6268,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,(R Z7512 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4316 u91 91) u93 93),Z7842,(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2083,(R Z5723 u107 107),Z2083,Z2083⟩,⟨Z3119,Z6739,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4607 u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z5826 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6906,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z555 12),(R Z4959 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1706,(R Z5433 u91 91),Z1706,Z1706⟩,⟨Z2605,Z6031,Z2605,Z2605⟩,⟨Z3670,Z7156,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z828 1),(R Z5071 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1893,(R Z5519 u93 93),Z1893,Z1893⟩,⟨(R Z2850 u56 56),Z6452,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3875,Z7559,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4354 u91 91) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R Z5227 u93 93) u109 109),Z1123,Z1123⟩,⟨Z2164,(R Z5754 u107 107),Z2164,Z2164⟩,⟨(R u126 Z3200 126),Z6795,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4699 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1470 u30 30),(R (R Z5351 u90 90) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2417,(R Z5846 u127 127),Z2417,Z2417⟩,⟨Z3505,Z6980,Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4990 u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1754 100),(R (R Z5465 u91 91) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3733,Z7212,Z3733,Z3733⟩⟩,⟨⟨Z885,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z885,Z885⟩,⟨Z1937,(R (R Z5559 u93 93) u109 109),Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6528,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4068 u93 93),(R Z7694 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4406 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R (R Z5786 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u126 Z3306 126),(R Z6841 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4910 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1579,(R (R Z5385 u90 90) u107 107),Z1579,Z1579⟩,⟨(R Z2475 u64 64),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩,⟨⟨(R Z703 u110 110),(R Z5020 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1817 u107 107),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u100 Z2700 100),(R Z6194 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3780,(R Z7254 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u19 (R Z943 u3 3) 19),(R Z5141 u84 84),(R u19 (R Z943 u3 3) 19),(R u19 (R Z943 u3 3) 19)⟩,⟨(R u7 Z1981 7),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6604,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4150 u84 84),(R Z7745 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7752 u28 28),(R u1 Z6 1)⟩,⟨(R u19 Z977 19),(R Z5150 u84 84),(R u19 Z977 19),(R u19 Z977 19)⟩,⟨(R u7 Z1992 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6636,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,(R (R Z4420 u93 93) u127 127),Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5283 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2252 12),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3320,(R Z6847 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5390 u90 90) u109 109),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5890,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3574,(R Z7043 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5029 u109 109),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u100 Z1849 100),(R (R Z5490 u91 91) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2725,Z6216,Z2725,Z2725⟩,⟨Z3799,Z7262,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4283 u90 90) u109 109),Z7781,(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,(R (R Z5649 u117 117) u127 127),Z2030,Z2030⟩,⟨(R Z3092 u64 64),Z6712,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4570,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5309 u117 117) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2313,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2313,Z2313⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z503 12),(R Z4945 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1666 1),(R (R Z5418 u91 91) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2573,(R Z5992 u28 28),Z2573,Z2573⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u100 Z1866 100),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2792 62),Z6356,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,(R Z7522 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4331 u91 91),Z7852,(R u1 Z43 1)⟩,⟨Z1106,(R Z5206 u90 90),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z5736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6746,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4635 u109 109) u117 117),Z334,Z334⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5334 u90 90) u93 93),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2370,(R (R Z5833 u109 109) u117 117),Z2370,Z2370⟩,⟨Z3446,Z6925,Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4966 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1735 u36 36),(R (R Z5439 u91 91) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2612,Z6056,Z2612,Z2612⟩,⟨Z3691,Z7167,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R Z5540 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6476,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3880,Z7565,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1128,(R (R Z5234 u93 93) u127 127),Z1128,Z1128⟩,⟨Z2186,(R (R Z5760 u107 107) u127 127),Z2186,Z2186⟩,⟨(R u126 Z3208 126),Z6803,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4718 u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R Z5371 u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5854 u56 56) u120 120),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z654 16),Z5006,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1763,(R (R Z5472 u91 91) u127 127),Z1763,Z1763⟩,⟨(R Z2664 u83 83),(R Z6132 u28 28),(R Z2664 u83 83),(R Z2664 u83 83)⟩,⟨Z3741,(R Z7238 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1950,(R Z5566 u93 93),Z1950,Z1950⟩,⟨(R u121 Z2952 121),(R Z6552 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4092 u109 109),Z7727,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4243 u56 56) u120 120),(R Z7759 u28 28),(R u1 Z14 1)⟩,⟨Z986,(R (R (R Z5157 u84 84) u107 107) u109 109),Z986,Z986⟩,⟨(R u7 Z1997 7),(R Z5625 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6656,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,Z4450,Z291,Z291⟩,⟨Z1187,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1187,Z1187⟩,⟨(R u12 Z2261 12),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3325,Z6867,Z3325,Z3325⟩⟩,⟨⟨Z473,Z4926,Z473,Z473⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5397 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z5918,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7051,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5035 u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1853 100),(R Z5494 u91 91),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2735,Z6232,Z2735,Z2735⟩,⟨Z3809,Z7290,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u90 90),Z7796,(R u65 Z30 65)⟩,⟨Z1076,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1076,Z1076⟩,⟨(R (R Z2055 u36 36) u56 56),Z5710,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3102,Z6725,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4591 u107 107) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R Z5317 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2320,(R Z5818 u109 109),Z2320,Z2320⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4950 u90 90),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z5424 u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,Z6008,Z2584,Z2584⟩,⟨Z3645,(R Z7133 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5063 u84 84),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R u100 Z1870 100),(R (R Z5512 u93 93) u107 107),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2825,Z6376,Z2825,Z2825⟩,⟨Z3862,(R Z7529 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4338 u91 91) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5211 u91 91),Z1112,Z1112⟩,⟨Z2143,(R Z5746 u127 127),Z2143,Z2143⟩,⟨(R u62 Z3181 62),Z6753,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4648 u109 109) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2407,(R (R Z5837 u109 109) u127 127),Z2407,Z2407⟩,⟨Z3469,Z6931,Z3469,Z3469⟩⟩,⟨⟨Z615,(R (R Z4975 u93 93) u117 117),Z615,Z615⟩,⟨Z1744,(R (R Z5455 u91 91) u107 107),Z1744,Z1744⟩,⟨(R u19 Z2623 19),Z6080,(R u19 Z2623 19),(R u19 Z2623 19)⟩,⟨Z3710,Z7184,Z3710,Z3710⟩⟩,⟨⟨Z866,(R (R Z5089 u84 84) u91 91),Z866,Z866⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5550 u93 93) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6496 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3885,(R Z7648 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5246 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z5768,Z2194,Z2194⟩,⟨Z3230,(R Z6829 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1563,(R Z5377 u90 90),Z1563,Z1563⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5860 u56 56) u120 120),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R Z6998 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z663 16),(R Z5012 u107 107),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R Z5477 u91 91) u107 107) u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2670,Z6152,Z2670,Z2670⟩,⟨Z3758,Z7244,Z3758,Z3758⟩⟩,⟨⟨(R u19 Z921 19),(R (R Z5118 u84 84) u107 107),(R u19 Z921 19),(R u19 Z921 19)⟩,⟨Z1963,(R Z5575 u93 93),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z6576,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4119 u127 127),(R Z7737 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4256 u90 90) u91 91),(R Z7764 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z1030,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1030,Z1030⟩,⟨(R u71 Z2013 71),Z5633,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z295,(R Z4467 u127 127),Z295,Z295⟩,⟨(R Z1206 u56 56),Z5296,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u100 Z2285 100),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3333,Z6881,Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4931,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1650,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7064,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R Z5041 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1858 100),(R (R Z5498 u91 91) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2744,(R Z6256 u28 28),Z2744,Z2744⟩,⟨Z3824,(R Z7357 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7831,(R u65 Z34 65)⟩,⟨Z1083,(R (R Z5192 u84 84) u127 127),Z1083,Z1083⟩,⟨Z2071,(R (R Z5717 u107 107) u109 109),Z2071,Z2071⟩,⟨Z3107,Z6734,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R Z4596 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5321 u90 90) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R (R Z5822 u109 109) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z550 12),(R Z4955 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5428 u56 56) u91 91) u93 93) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2598,Z6024,Z2598,Z2598⟩,⟨Z3663,Z7141,Z3663,Z3663⟩⟩,⟨⟨(R u19 (R u1 Z814 1) 19),(R Z5068 u84 84),(R u19 (R u1 Z814 1) 19),(R u19 (R u1 Z814 1) 19)⟩,⟨Z1879,(R Z5516 u93 93),Z1879,Z1879⟩,⟨Z2840,Z6392,Z2840,Z2840⟩,⟨Z3868,Z7548,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4344 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1118,Z1118⟩,⟨Z2159,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2159,Z2159⟩,⟨(R u126 Z3195 126),Z6761,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4682 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1461,(R Z5346 u90 90),Z1461,Z1461⟩,⟨Z2412,(R Z5842 u127 127),Z2412,Z2412⟩,⟨Z3500,Z6958,Z3500,Z3500⟩⟩,⟨⟨Z623,(R Z4983 u109 109),Z623,Z623⟩,⟨(R u100 Z1751 100),(R (R (R Z5461 u56 56) u91 91) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u19 Z2632 19),Z6103,(R u19 Z2632 19),(R u19 Z2632 19)⟩,⟨Z3718,Z7209,Z3718,Z3718⟩⟩,⟨⟨Z878,(R (R Z5096 u84 84) u91 91),Z878,Z878⟩,⟨Z1928,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2944 57),Z6512,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4058 u90 90),(R Z7688 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R (R Z5780 u56 56) u120 120),Z2212,Z2212⟩,⟨(R Z3234 u64 64),Z6837,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1569,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1569,Z1569⟩,⟨(R u16 Z2461 16),(R (R Z5866 u56 56) u120 120),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3551,Z7015,Z3551,Z3551⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5016,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u100 Z1794 100),(R (R Z5481 u91 91) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6180,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,⟨Z3775,(R Z7251 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u19 (R Z938 u3 3) 19),(R (R Z5123 u84 84) u117 117),(R u19 (R Z938 u3 3) 19),(R u19 (R Z938 u3 3) 19)⟩,⟨(R Z1975 u110 110),(R (R Z5580 u93 93) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7742 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u90 90),(R Z7768 u28 28),(R u65 Z22 65)⟩,⟨Z1046,(R Z5173 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z5642 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z6692,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4555 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z5301,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2304,(R (R Z5810 u107 107) u127 127),Z2304,Z2304⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4941 u90 90),Z493,Z493⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,Z5976,Z2560,Z2560⟩,⟨Z3616,Z7092,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z5050 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1862 100),(R (R Z5502 u91 91) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2780 62),Z6272,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,Z7515,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4318 u91 91),Z7844,(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R Z5198 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5726 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z6741,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u19 Z1352 19),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u19 Z1352 19),(R u19 Z1352 19)⟩,⟨(R u62 Z2364 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3439,Z6916,Z3439,Z3439⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4961 u91 91),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1712,(R (R Z5435 u91 91) u109 109),Z1712,Z1712⟩,⟨Z2607,Z6032,Z2607,Z2607⟩,⟨Z3675,Z7158,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5072 u84 84) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1894,(R (R Z5520 u93 93) u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6456 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7560,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4355 u91 91) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5229 u93 93),Z1124,Z1124⟩,⟨Z2166,(R Z5755 u107 107),Z2166,Z2166⟩,⟨(R u126 Z3201 126),(R Z6796 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4700 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),(R Z5363 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2420,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2420,Z2420⟩,⟨Z3506,(R Z6982 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5002,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1755,(R Z5467 u91 91),Z1755,Z1755⟩,⟨Z2660,Z6124,Z2660,Z2660⟩,⟨Z3735,Z7213,Z3735,Z3735⟩⟩,⟨⟨Z897,(R (R (R Z5101 u84 84) u91 91) u127 127),Z897,Z897⟩,⟨Z1942,(R (R Z5561 u93 93) u109 109),Z1942,Z1942⟩,⟨(R u57 Z2948 57),Z6532,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4082,(R Z7695 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4408 u93 93) u117 117),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5278 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2245,Z2245⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6843 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4911 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2485,(R (R Z5871 u117 117) u127 127),Z2485,Z2485⟩,⟨Z3568,Z7036,Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5021 u107 107) u109 109),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u100 Z1845 100),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2706 100),(R Z6196 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3782,(R Z7255 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u19 Z971 19),(R (R Z5144 u84 84) u117 117),(R u19 Z971 19),(R u19 Z971 19)⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6612,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7746 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7753 u28 28),(R u1 Z7 1)⟩,⟨(R u19 Z980 19),(R Z5151 u84 84),(R u19 Z980 19),(R u19 Z980 19)⟩,⟨(R u7 Z1993 7),(R Z5616 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z271,Z4432,Z271,Z271⟩,⟨(R u71 Z1175 71),(R (R Z5284 u107 107) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R (R Z5794 u107 107) u109 109),Z2254,Z2254⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z453 12),(R Z4919 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5898,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5030 u109 109),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u100 Z1850 100),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2729,Z6220,Z2729,Z2729⟩,⟨Z3801,Z7275,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4284 u90 90) u109 109),Z7787,(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5181 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u36 36),(R (R Z5650 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6713,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4579 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2316,Z2316⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u3 3),(R Z4946 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u1 Z1672 1),(R (R Z5420 u91 91) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z5996,Z2576,Z2576⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5058 u84 84) u91 91),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u100 Z1867 100),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u126 Z2815 126),Z6360,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,(R Z7524 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4332 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5207 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6748,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4636 u109 109) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5335 u90 90) u93 93),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2401,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2401,Z2401⟩,⟨Z3447,Z6926,Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4968 u93 93),Z599,Z599⟩,⟨(R Z1736 u36 36),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2613,Z6060,Z2613,Z2613⟩,⟨Z3696,Z7168,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R (R Z5541 u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6480,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3881,Z7566,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4362 u91 91),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨(R Z2187 u110 110),(R Z5761 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6804,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z387,(R (R Z4722 u56 56) u120 120),Z387,Z387⟩,⟨Z1554,(R (R Z5373 u90 90) u107 107),Z1554,Z1554⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3531,(R Z6993 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u16 Z656 16),(R Z5008 u117 117),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1765,(R (R (R Z5473 u91 91) u107 107) u109 109),Z1765,Z1765⟩,⟨(R Z2665 u83 83),Z6136,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3742,Z7240,Z3742,Z3742⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5114 u84 84) u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1951,Z1951⟩,⟨(R u121 Z2954 121),(R Z6560 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4104,Z7732,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R Z7760 u28 28),(R u1 Z15 1)⟩,⟨Z989,(R (R Z5158 u84 84) u107 107),Z989,Z989⟩,⟨(R u71 Z2007 71),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6660,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R (R Z4459 u56 56) u120 120),Z292,Z292⟩,⟨Z1193,Z5292,Z1193,Z1193⟩,⟨(R u100 Z2279 100),(R Z5800 u107 107),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩,⟨⟨Z484,Z4927,Z484,Z484⟩,⟨Z1637,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z5930,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7054,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),Z5036,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1854 100),(R (R Z5495 u91 91) u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2738,Z6240,Z2738,Z2738⟩,⟨Z3818,Z7291,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4296 u90 90),Z7809,(R u65 Z31 65)⟩,⟨Z1077,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u100 Z2061 100),Z5711,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3103,Z6729,Z3103,Z3103⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4592 u107 107) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2321,(R (R Z5819 u109 109) u117 117),Z2321,Z2321⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4951 u90 90) u127 127),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z5425 u91 91) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6012,Z2585,Z2585⟩,⟨Z3647,(R Z7134 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R Z5064 u84 84) u107 107),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1871,(R (R Z5513 u93 93) u109 109),Z1871,Z1871⟩,⟨Z2836,Z6380,Z2836,Z2836⟩,⟨Z3863,(R Z7530 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4339 u91 91) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5214 u91 91) u109 109),Z1113,Z1113⟩,⟨Z2147,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2147,Z2147⟩,⟨(R u62 Z3182 62),(R Z6754 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4654,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5341 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2408,Z5838,Z2408,Z2408⟩,⟨Z3472,(R Z6949 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z618,(R (R (R Z4976 u56 56) u93 93) u120 120),Z618,Z618⟩,⟨Z1746,(R Z5457 u91 91),Z1746,Z1746⟩,⟨(R u19 Z2626 19),Z6084,(R u19 Z2626 19),(R u19 Z2626 19)⟩,⟨Z3713,Z7203,Z3713,Z3713⟩⟩,⟨⟨Z868,(R (R Z5091 u84 84) u91 91),Z868,Z868⟩,⟨Z1924,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6500,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3886,Z7674,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5260 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R (R Z5771 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3231,Z6832,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1564,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1564,Z1564⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3547,(R Z6999 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z677 u30 30),(R Z5013 u109 109),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2675,Z6160,Z2675,Z2675⟩,⟨Z3760,Z7245,Z3760,Z3760⟩⟩,⟨⟨(R u19 Z924 19),(R (R Z5119 u84 84) u109 109),(R u19 Z924 19),(R u19 Z924 19)⟩,⟨Z1966,(R (R Z5576 u93 93) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4123 u84 84),(R Z7738 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u90 90),(R Z7765 u28 28),(R u65 Z19 65)⟩,⟨Z1032,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),Z6680,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z296,(R Z4524 u109 109),Z296,Z296⟩,⟨(R Z1207 u56 56),(R Z5297 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5807 u107 107) u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3337,Z6883,Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4934 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1653 u80 80),(R Z5406 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2547 121),Z5960,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7085 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5044 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1859 100),(R (R Z5499 u91 91) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2745,Z6260,Z2745,Z2745⟩,⟨Z3825,(R Z7502 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),Z7840,Z35⟩,⟨Z1088,(R (R Z5193 u90 90) u91 91),Z1088,Z1088⟩,⟨(R u100 Z2074 100),(R Z5718 u107 107),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3117,Z6737,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R Z4602 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5322 u90 90) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R (R Z5824 u109 109) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6903,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4956 u91 91),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u65 Z1703 65),(R (R Z5429 u91 91) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6028,Z2599,Z2599⟩,⟨Z3665,Z7148,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5069 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R (R Z5517 u93 93) u117 117),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6397,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,Z7551,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4346 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5221 u91 91) u127 127),Z1119,Z1119⟩,⟨Z2161,(R Z5752 u127 127),Z2161,Z2161⟩,⟨(R u126 Z3197 126),Z6762,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4683 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1464,(R (R Z5348 u90 90) u117 117),Z1464,Z1464⟩,⟨Z2413,(R Z5843 u117 117),Z2413,Z2413⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4987 u117 117),Z625,Z625⟩,⟨(R u100 Z1752 100),(R Z5462 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u19 Z2633 19),Z6104,(R u19 Z2633 19),(R u19 Z2633 19)⟩,⟨Z3719,Z7210,Z3719,Z3719⟩⟩,⟨⟨Z879,(R (R Z5097 u84 84) u91 91),Z879,Z879⟩,⟨Z1929,(R (R Z5557 u93 93) u107 107),Z1929,Z1929⟩,⟨(R u57 Z2945 57),Z6516,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4060 u90 90),(R Z7690 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u19 (R u7 Z1146 7) 19),(R Z5273 u117 117),(R u19 (R u7 Z1146 7) 19),(R u19 (R u7 Z1146 7) 19)⟩,⟨Z2214,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2214,Z2214⟩,⟨(R u126 Z3302 126),Z6838,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4906 u84 84) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1574,(R (R Z5383 u90 90) u107 107),Z1574,Z1574⟩,⟨(R u16 Z2463 16),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3563,Z7021,Z3563,Z3563⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5018 u56 56) u120 120),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u100 Z1797 100),(R (R Z5482 u91 91) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2694,Z6188,Z2694,Z2694⟩,⟨Z3776,(R Z7252 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u19 (R Z940 u3 3) 19),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u19 (R Z940 u3 3) 19),(R u19 (R Z940 u3 3) 19)⟩,⟨(R Z1976 u110 110),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2963 121),Z6596,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7743 u28 28),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4278 u90 90) u107 107),Z7778,(R u65 Z23 65)⟩,⟨Z1047,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6705,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4556 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5304 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2306,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2306,Z2306⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z497 12),(R Z4942 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1658 u80 80),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2563,Z5984,Z2563,Z2563⟩,⟨Z3619,Z7093,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1863 100),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2781 62),Z6276,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,Z7518,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4319 u91 91),Z7846,(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,Z6743,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u19 Z1358 19),(R (R Z5327 u90 90) u93 93),(R u19 Z1358 19),(R u19 Z1358 19)⟩,⟨(R u62 Z2365 62),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,Z6918,Z3441,Z3441⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R (R Z4962 u91 91) u117 117),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1718,(R Z5436 u91 91),Z1718,Z1718⟩,⟨Z2608,Z6036,Z2608,Z2608⟩,⟨Z3677,Z7159,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z5537 u93 93),Z1895,Z1895⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3877,Z7561,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4356 u91 91) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5230 u93 93),Z1125,Z1125⟩,⟨Z2171,(R Z5756 u107 107),Z2171,Z2171⟩,⟨(R u126 Z3203 126),Z6799,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4706 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1541 126),(R (R Z5364 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R (R Z5850 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3512,Z6986,Z3512,Z3512⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5003 u107 107),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1756,(R Z5468 u91 91),Z1756,Z1756⟩,⟨(R Z2661 u83 83),Z6128,(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3737,Z7214,Z3737,Z3737⟩⟩,⟨⟨Z909,(R (R Z5102 u84 84) u93 93),Z909,Z909⟩,⟨Z1943,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1943,Z1943⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4084,(R Z7696 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4411 u56 56) u93 93) u120 120),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5279 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2246 12),(R (R Z5789 u107 107) u109 109),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,(R Z6844 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4914 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R Z2501 u110 110),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3569,Z7037,Z3569,Z3569⟩⟩,⟨⟨Z705,(R Z5022 u107 107),Z705,Z705⟩,⟨(R u100 Z1846 100),(R (R (R Z5487 u91 91) u109 109) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6200,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,(R Z7256 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u19 Z973 19),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u19 Z973 19),(R u19 Z973 19)⟩,⟨(R u7 Z1986 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6620,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4162 u84 84),(R Z7747 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31511 ok31511)
