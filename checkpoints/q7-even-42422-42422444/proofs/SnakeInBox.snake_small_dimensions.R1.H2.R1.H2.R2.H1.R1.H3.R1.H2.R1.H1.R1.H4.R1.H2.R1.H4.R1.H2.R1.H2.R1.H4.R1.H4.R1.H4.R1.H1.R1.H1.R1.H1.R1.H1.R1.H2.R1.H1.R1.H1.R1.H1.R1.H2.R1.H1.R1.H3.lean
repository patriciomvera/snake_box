import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s19740 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109961632350236) (lf 90117) (lf 90117)) (node (lf 32438747488291) (lf 123153758814294) (lf 32438747488291) (lf 32438747488291)) (node (lf 105785658228184424664121374) (lf 130854635896894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211)) (node (node (lf 900803498022609030) (lf 15301640244) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 136902151184537) (lf 828752500516749320) (lf 136902151184537) (lf 136902151184537)) (lf 7047274569) (lf 3506557)) (node (node (lf 14161240211) (lf 126458467762266) (lf 14161240211) (lf 14161240211)) (node (lf 46734143692867) (lf 8560145011103226118156) (lf 46734143692867) (lf 46734143692867)) (lf 7986798647) (lf 15301927012)) (node (node (lf 15944730714125) (lf 1035930175722176566) (lf 15944730714125) (lf 15944730714125)) (node (lf 5167996941) (lf 855768595756744730) (lf 5167996941) (lf 5167996941)) (lf 3195163) (lf 1008916276754251848))) (node (node (node (lf 1335431) (lf 1035913683047710748) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 101166076616740) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181492323) (lf 8560289153779092930622) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 7527046280383705464964) (lf 1032246) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855786745484361882) (lf 118759604944904) (lf 855786745484361882) (lf 855786745484361882)) (lf 7315742821) (lf 774702701744422923)) (node (node (lf 85771907383428) (lf 1032298) (lf 85771907383428) (lf 85771907383428)) (node (lf 47834058006599) (lf 765693303332274196) (lf 47834058006599) (lf 47834058006599)) (lf 1007723) (lf 864785690750451723)) (node (node (lf 4228112407) (lf 119852807929910) (lf 4228112407) (lf 4228112407)) (node (lf 14966972619) (lf 891809487940616224) (lf 14966972619) (lf 14966972619)) (lf 3211559) (lf 1026943869403299936))) (node (node (node (lf 4630814725) (lf 1035913683047972892) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 7231790284410349322248) (lf 16040468655) (lf 16040468655)) (lf 127558718603460) (lf 3408231)) (node (node (lf 1695879) (lf 125357211287616) (lf 1695879) (lf 1695879)) (node (lf 96111964126363120197550110) (lf 6272559594774731063308) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 860209) (lf 774704900767711243)) (node (node (lf 18143619768329) (lf 1116987274044571692) (lf 18143619768329) (lf 18143619768329)) (node (lf 40136939708425) (lf 999900282278887444) (lf 40136939708425) (lf 40136939708425)) (lf 3482023) (lf 136348502523956)) (node (node (lf 87046201075363972785569808) (lf 102263037788218) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1531287650685304900) (lf 855785095276511268) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3506485) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 11543429164) (lf 1122439) (lf 1122439)) (node (lf 105564995944592) (lf 693629111553441800) (lf 105564995944592) (lf 105564995944592)) (lf 135805324288199) (lf 3506547)) (node (node (lf 11879456909) (lf 14630469716) (lf 11879456909) (lf 11879456909)) (node (lf 106115624272048) (lf 765688905285763084) (lf 106115624272048) (lf 106115624272048)) (lf 1859763) (lf 425995)) (node (node (lf 7969822186296669536392) (lf 112158642372660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128106595131529) (lf 7010501420816051503126) (lf 128106595131529) (lf 128106595131529)) (lf 3244303) (lf 102260219002891)) (node (node (lf 55528894341157) (lf 1035937872303784008) (lf 55528894341157) (lf 55528894341157)) (node (lf 136354006106264) (lf 7231979454286396899370) (lf 136354006106264) (lf 136354006106264)) (lf 3440961) (lf 83571339853848)))) (node (node (node (node (lf 155659) (lf 123155772080156) (lf 155659) (lf 155659)) (node (lf 837765199746654346) (lf 1035951068054077536) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123160269275294) (lf 118760544862278) (lf 123160269275294) (lf 123160269275294)) (lf 3375445)) (node (node (lf 614411) (lf 1032244) (lf 614411) (lf 614411)) (node (lf 16644513944) (lf 7231871349203642138632) (lf 16644513944) (lf 16644513944)) (lf 136904835916005) (lf 3408255)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926090784102505085681668) (lf 1071965572361142284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1693419988264583272) (lf 1138794)) (node (node (lf 86322065875085) (lf 105558888153142) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758972100) (lf 7305658335394219212826) (lf 13758972100) (lf 13758972100)) (lf 3391773) (lf 9060401236))) (node (node (node (lf 1335443) (lf 85767678771228) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 5460866824533992112136) (lf 11611185293) (lf 11611185293)) (node (lf 15504023779) (lf 1071967775276744774) (lf 15504023779) (lf 15504023779)) (lf 3375457)) (node (node (lf 647215) (lf 119859250413626) (lf 647215) (lf 647215)) (node (lf 1581229) (lf 7305793433487435923464) (lf 1581229) (lf 1581229)) (lf 893005) (lf 837753097467133963)) (node (node (lf 47832447000599) (lf 94563771793452) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217785703672605851654) (lf 118757188173844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1720444884832141406) (lf 1008900883591462956)) (node (node (lf 12819095707) (lf 1117012562409111606) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 14497021984) (lf 16040845519) (lf 16040845519)) (lf 3162411) (lf 125351439925259))) (node (node (node (lf 13221568645) (lf 8412697168098940895260) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 5682272789415183171592) (lf 12819226791) (lf 12819226791)) (lf 127558718357668) (lf 3441003)) (node (node (lf 7600842271574581133446) (lf 12885934144) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864796144299262110) (lf 7231790286609372577804) (lf 864796144299262110) (lf 864796144299262110)) (lf 974931) (lf 837755296490422283)) (node (node (lf 84122774184073) (lf 5771804724) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047028805) (lf 972881983049285652) (lf 7047028805) (lf 7047028805)) (lf 3211529) (lf 105562176487478)) (node (node (lf 2886000675) (lf 102263037968442) (lf 2886000675) (lf 2886000675)) (node (lf 52232641470535) (lf 8560145024297365651492) (lf 52232641470535) (lf 52232641470535)) (lf 3424567) (lf 10201251864))) (node (node (node (lf 1122313) (lf 11543593004) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 7453178234893030866952) (lf 3557187603) (lf 3557187603)) (lf 135805726941383) (lf 3424633)) (node (node (lf 1543675923) (lf 868436) (lf 1543675923) (lf 1543675923)) (node (lf 6644342851) (lf 828752500785184780) (lf 6644342851) (lf 6644342851)) (lf 958565) (lf 1138742)) (node (node (lf 50031738724379) (lf 8456405044) (lf 50031738724379) (lf 50031738724379)) (node (lf 1044945627757707400) (lf 891813891356016662) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3178773) (lf 102261695397899)) (node (node (lf 125355399856260) (lf 8265123239698251857992) (lf 125355399856260) (lf 125355399856260)) (node (lf 122610245066955) (lf 130856380612650) (lf 122610245066955) (lf 122610245066955)) (lf 3359043) (lf 864774696976515096)))) (node (node (node (node (lf 548899) (lf 136349911810076) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 909801899371872264) (lf 26941055131685) (lf 26941055131685)) (node (lf 193520556818464) (lf 122060287705182) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 1663115) (lf 688182) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957909034) (lf 7231889363602151653384) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 128108541542600) (lf 3539327)) (node (node (lf 46732801122309) (lf 15033417824) (lf 46732801122309) (lf 46732801122309)) (node (lf 125907840344261) (lf 828744804740546580) (lf 125907840344261) (lf 125907840344261)) (lf 136905775456473) (lf 1106046)) (node (node (lf 1302559) (lf 105561572507702) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 7305793443383040573466) (lf 1695823) (lf 1695823)) (lf 3178785) (lf 7114227723))) (node (node (node (lf 872488965) (lf 85769020948508) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 6124949611188743929864) (lf 3288719399) (lf 3288719399)) (node (lf 15504007331) (lf 8560289158177139441734) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 1302673) (lf 12483117114) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 8560181037701221892104) (lf 1564735) (lf 1564735)) (lf 16040902862) (lf 83571944112152)) (node (node (lf 84023517546408279781031942) (lf 9150449846254446313516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 927851487757353094) (lf 7305649324896429572116) (lf 927851487757353094) (lf 927851487757353094)) (lf 3187075) (lf 9328574516)) (node (node (lf 14966841503) (lf 7527136375461634375738) (lf 14966841503) (lf 14966841503)) (node (lf 12396644405983100600336) (lf 1044943972181000224) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3522861) (lf 7084252369413516525592))) (node (node (node (lf 11074183301) (lf 8486511165991677591580) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 6272568599774962565128) (lf 4362477615) (lf 4362477615)) (lf 13208400238713586335814) (lf 3375473)) (node (node (lf 139277) (lf 125357748158536) (lf 139277) (lf 139277)) (node (lf 35738356162593) (lf 8191020978444014092300) (lf 35738356162593) (lf 35738356162593)) (lf 811091) (lf 85770967367708)) (node (node (lf 119309428007063) (lf 864793387331960884) (lf 119309428007063) (lf 119309428007063)) (node (lf 119310502125765) (lf 8560181044298291658772) (lf 119310502125765) (lf 119310502125765)) (lf 3326217) (lf 9060401206)) (node (node (lf 11476983971) (lf 105561572687936) (lf 11476983971) (lf 11476983971)) (node (lf 12618104422856248672326) (lf 882806693175001126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473723) (lf 10201415704))) (node (node (node (lf 79791760533807327459983364) (lf 12482723892) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703188) (lf 101164196823048) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 9076870068535266394278) (lf 3539321)) (node (node (lf 10134659219) (lf 15033172054) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 7010528436916257636364) (lf 13356277955) (lf 13356277955)) (lf 8523817079) (lf 12885426187)) (node (node (lf 120407060603027) (lf 1117012562409111604) (lf 120407060603027) (lf 120407060603027)) (node (lf 99740291179273090748661770) (lf 972881983183503382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3211543) (lf 105558753935371)) (node (node (lf 10847144907794593103878) (lf 112157300260940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122060489244826) (lf 7453340386469849055280) (lf 122060489244826) (lf 122060489244826)) (lf 3342661) (lf 83571340115992)))) (node (node (node (node (lf 1204357) (lf 864776894657495068) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 101165002874900) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101313240) (lf 8560172060188781084734) (lf 15101313240) (lf 15101313240)) (lf 3424599)) (node (node (lf 81000834017446539126980612) (lf 15301640246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819325099) (lf 855785093397463048) (lf 12819325099) (lf 12819325099)) (lf 13355992207901063921706) (lf 9060401163)) (node (node (lf 702645114753925252) (lf 15301853284) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026930679425286276) (lf 6272586620770541846548) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136905708339384) (lf 94567328546860)) (node (node (lf 6375612447) (lf 5772050486) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 891802890870751264) (lf 5302214727) (lf 5302214727)) (lf 3178789) (lf 123154362794070))) (node (node (node (lf 1409392645) (lf 8043645193033766928412) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 7305541231908302716936) (lf 4228243495) (lf 4228243495)) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 1433739) (lf 12885590080) (lf 1433739) (lf 1433739)) (node (lf 69823350956087) (lf 5682263784414951669772) (lf 69823350956087) (lf 69823350956087)) (lf 131407076245678) (lf 1116976279532273688)) (node (node (lf 86871553228934) (lf 1026915280154820652) (lf 86871553228934) (lf 86871553228934)) (node (lf 1035941177349128326) (lf 855785094202769428) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3318163) (lf 9060401204)) (node (node (lf 53330676293657) (lf 8486403096093294919738) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107619411) (lf 7010528450110397169700) (lf 6107619411) (lf 6107619411)) (lf 3375413) (lf 94568200896536))) (node (node (node (lf 73735) (lf 102266124582956) (lf 73735) (lf 73735)) (node (lf 105564995961004) (lf 7305586267904576503816) (lf 105564995961004) (lf 105564995961004)) (lf 128108608643239) (lf 3359091)) (node (node (lf 3288604689) (lf 13422805064) (lf 3288604689) (lf 3288604689)) (node (lf 12953575609) (lf 6272586616372495335436) (lf 12953575609) (lf 12953575609)) (lf 2023651) (lf 1116978478555529244)) (node (node (lf 119309428007049) (lf 981890277923356724) (lf 119309428007049) (lf 119309428007049)) (node (lf 119310502125705) (lf 101165136347158) (lf 119310502125705) (lf 119310502125705)) (lf 3260685) (lf 136348502523958)) (node (node (lf 15235113123) (lf 1008911876761583680) (lf 15235113123) (lf 15235113123)) (node (lf 136904298930329) (lf 999900283486847014) (lf 136904298930329) (lf 136904298930329)) (lf 3309887) (lf 8043555118842196099096))) (node (node (node (lf 684626317392527492) (lf 688180) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239992635415) (lf 118756382867464) (lf 30239992635415) (lf 30239992635415)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 10403111059) (lf 16643981398) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 882806691430170636) (lf 15235342531) (lf 15235342531)) (lf 8523800679) (lf 1106004)) (node (node (lf 8043618172539877081226) (lf 918836583665713206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 981897982156300426) (lf 130856380448790) (lf 981897982156300426) (lf 981897982156300426)) (lf 3408153) (lf 1026926274868150283)) (node (node (lf 1035923583015338118) (lf 126452293746772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 69825498701915) (lf 882809992917844030) (lf 69825498701915) (lf 69825498701915)) (lf 3260743) (lf 94568469331996))))) (node (node (node (node (node (lf 155653) (lf 10469670940) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 8412724223781565628506) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123160269373646) (lf 891820490707484740) (lf 123160269373646) (lf 123160269373646)) (lf 3178833)) (node (node (lf 106507) (lf 15435874356) (lf 106507) (lf 106507)) (node (lf 12886417560) (lf 6494001586253917896712) (lf 12886417560) (lf 12886417560)) (lf 8121032805) (lf 3539325)) (node (node (lf 7748434236364146507923) (lf 14630600794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 1071961174314565644) (lf 46734412161093) (lf 46734412161093)) (lf 7986667575) (lf 15436144742)) (node (node (lf 18143888187405) (lf 102261695397942) (lf 18143888187405) (lf 18143888187405)) (node (lf 5167947789) (lf 891797393312579610) (lf 5167947789) (lf 5167947789)) (lf 3244315) (lf 1026930675263766600))) (node (node (node (lf 1597575) (lf 85770363109404) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 101166210785318) (lf 95119232770189) (lf 95119232770189)) (node (lf 6913024067) (lf 7453376426261984362564) (lf 6913024067) (lf 6913024067)) (lf 3539291)) (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (node (lf 1581243) (lf 1044936277747367944) (lf 1581243) (lf 1581243)) (lf 7315742797) (lf 83571943833624)) (node (node (lf 85772108734596) (lf 16644030584) (lf 85772108734596) (lf 85772108734596)) (node (lf 56630687899719) (lf 101165002129428) (lf 56630687899719) (lf 56630687899719)) (lf 1007707) (lf 94567060373548)) (node (node (lf 6375596055) (lf 123151745466422) (lf 6375596055) (lf 6375596055)) (node (lf 16040714443) (lf 130853695258656) (lf 16040714443) (lf 16040714443)) (lf 3227943) (lf 1035951068658057312))) (node (node (node (lf 9463472261) (lf 85770363371548) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 7305577260705321746440) (lf 11745452199) (lf 11745452199)) (lf 127558718603428) (lf 3424615)) (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (node (lf 864796144299262110) (lf 6493920523659648335884) (lf 864796144299262110) (lf 864796144299262110)) (lf 202317388120112) (lf 774704907143184412)) (node (node (lf 18143619751945) (lf 102258474139700) (lf 18143619751945) (lf 18143619751945)) (node (lf 7047028807) (lf 1044936278552674324) (lf 7047028807) (lf 7047028807)) (lf 3514795) (lf 8456142859)) (node (node (lf 1335331) (lf 102263037804602) (lf 1335331) (lf 1335331)) (node (lf 1531287650685304852) (lf 891813892295540772) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522869) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 119858310889516) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 828747002958528520) (lf 3691421747) (lf 3691421747)) (lf 128108608413863) (lf 3252619)) (node (node (lf 11879456905) (lf 15033172052) (lf 11879456905) (lf 11879456905)) (node (lf 4765294659) (lf 101164465258508) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 1138740)) (node (node (lf 972878684850667656) (lf 119852807913524) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128107668906121) (lf 828753600967917590) (lf 128107668906121) (lf 128107668906121)) (lf 3260687) (lf 102263910203450)) (node (node (lf 10773348923200854310916) (lf 981894675970048072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1794139) (lf 7305766430581369323562) (lf 1794139) (lf 1794139)) (lf 3473729) (lf 864774695634255896)))) (node (node (node (node (lf 286731) (lf 125354795368476) (lf 286731) (lf 286731)) (node (lf 837764100167843978) (lf 1035953267077333092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122610177917086) (lf 999907981276201030) (lf 122610177917086) (lf 122610177917086)) (lf 3391829)) (node (node (lf 1155211) (lf 12482723894) (lf 1155211) (lf 1155211)) (node (lf 136352328261784) (lf 7305658325498614562824) (lf 136352328261784) (lf 136352328261784)) (lf 128108608659657) (lf 3441023)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 1071978766500872204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1693419988264583272) (lf 16644104312)) (node (node (lf 10537361557) (lf 1035933474257109046) (lf 10537361557) (lf 10537361557)) (node (lf 112713499443340) (lf 7305676349792728727578) (lf 112713499443340) (lf 112713499443340)) (lf 3473693) (lf 9328836692))) (node (node (node (lf 1597587) (lf 981870486713974812) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 5534653800828964536328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15369789635) (lf 999917877820375110) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 81605370723245044590002182) (lf 123157785346106) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581213) (lf 8560172030501967134728) (lf 1581213) (lf 1581213)) (lf 892973) (lf 864774695634010123)) (node (node (lf 84022336846697872777953286) (lf 981879282806997036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768226848774) (lf 1044916484389994516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1720444884832141374) (lf 1008900880973791243)) (node (node (lf 14966579355) (lf 126452293746742) (lf 14966579355) (lf 14966579355)) (node (lf 794703) (lf 891817184522125344) (lf 794703) (lf 794703)) (lf 3309867) (lf 136348502524010))) (node (node (node (lf 10000375941) (lf 8486484144393913319452) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 675614713043927048) (lf 16040452263) (lf 16040452263)) (lf 1892455) (lf 3457387)) (node (node (lf 1187857) (lf 13422461000) (lf 1187857) (lf 1187857)) (node (lf 105565935485086) (lf 7305577262904345001996) (lf 105565935485086) (lf 105565935485086)) (lf 974899) (lf 900805692213133323)) (node (node (lf 119307280507029) (lf 119852807667764) (lf 119307280507029) (lf 119307280507029)) (node (lf 4899512329) (lf 8560145015501272629268) (lf 4899512329) (lf 4899512329)) (lf 3227913) (lf 105557411676171)) (node (node (lf 6644097059) (lf 1116994970625966138) (lf 6644097059) (lf 6644097059)) (node (lf 47834326425623) (lf 828755801064947750) (lf 47834326425623) (lf 47834326425623)) (lf 3359035) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 136350985551916) (lf 40133852209157) (lf 40133852209157)) (node (lf 3959873587) (lf 738665108095631368) (lf 3959873587) (lf 3959873587)) (lf 135805726941351) (lf 3449251)) (node (node (lf 1812111379) (lf 16643981396) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 7010501415318493364236) (lf 5033746499) (lf 5033746499)) (lf 958549) (lf 12482723851)) (node (node (lf 85231410240267290920763402) (lf 119852807929908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1044953874296258696) (lf 118759605059606) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3195157) (lf 102263037575179)) (node (node (lf 125355869642884) (lf 981894678385999944) (lf 125355869642884) (lf 125355869642884)) (node (lf 122610245001371) (lf 855785096081817648) (lf 122610245001371) (lf 122610245001371)) (lf 3178821) (lf 7527172385566955733016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470015004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 909801899774525448) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101313240) (lf 15973679288) (lf 15101313240) (lf 15101313240)) (lf 3539285)) (node (node (lf 1155085) (lf 704566) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909018) (lf 828759097586614280) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136355080093896) (lf 83571943604235)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 125907571875973) (lf 7305586274501646270484) (lf 125907571875973) (lf 125907571875973)) (lf 136905775325369) (lf 1032203)) (node (node (lf 2214846491) (lf 1035937872303685686) (lf 2214846491) (lf 2214846491)) (node (lf 647243) (lf 7453376403172240179226) (lf 647243) (lf 647243)) (lf 3211553) (lf 136348502523988))) (node (node (node (lf 1409359877) (lf 85770363125788) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 6493884492663606050824) (lf 4228259887) (lf 4228259887)) (node (lf 1876069) (lf 1071984267951407174) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (node (lf 35738356244535) (lf 999917873659625480) (lf 35738356244535) (lf 35738356244535)) (lf 16040902830) (lf 981868290979348504)) (node (node (lf 711652314142883974) (lf 8412697176895033917484) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8486430125394151096454) (lf 828753600833699860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3195139) (lf 102258474123275)) (node (node (lf 35736342732825) (lf 864793388808405050) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728595) (lf 828753601907441700) (lf 1728595) (lf 1728595)) (lf 3178801) (lf 8043483061248158040088))) (node (node (node (lf 13221666949) (lf 1035913684658733084) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 6493929528659879837704) (lf 4362477613) (lf 4362477613)) (lf 13208400238713586335782) (lf 3408241)) (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (node (lf 175926223028272) (lf 8559955859918876213260) (lf 175926223028272) (lf 175926223028272)) (lf 811059) (lf 1008892087498440732)) (node (node (lf 101715094446217) (lf 1035930175722176564) (lf 101715094446217) (lf 101715094446217)) (node (lf 128106595147973) (lf 6125012669280108625942) (lf 128106595147973) (lf 128106595147973)) (lf 3178765) (lf 5771804683)) (node (node (lf 12013854883) (lf 8412697187890150195264) (lf 12013854883) (lf 12013854883)) (node (lf 12618104422856248672278) (lf 891813892429758502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3506491) (lf 136349643374616))) (node (node (node (lf 9740205138888510980100) (lf 12885426228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11363716796102272647188) (lf 882780298318970888) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 8781695141208057757862) (lf 3187075)) (node (node (lf 10403094675) (lf 15301640278) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 828759097855049740) (lf 13624713411) (lf 13624713411)) (lf 8121147495) (lf 12886040640)) (node (node (lf 120409073868947) (lf 126452293746740) (lf 120409073868947) (lf 120409073868947)) (node (lf 120410416455883) (lf 8560145016600784257046) (lf 120410416455883) (lf 120410416455883)) (lf 3227927) (lf 105562176667712)) (node (node (lf 10847144912193109417990) (lf 119852807929940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410617757850) (lf 8560145030894435418160) (lf 120410617757850) (lf 120410617757850)) (lf 3162439) (lf 981868287690981400)))) (node (node (node (node (lf 1335429) (lf 85767544537116) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 118757188919316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843416) (lf 8560181067388035842110) (lf 1843416) (lf 1843416)) (lf 3490135)) (node (node (lf 112711552966797) (lf 15435874358) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325083) (lf 882806691161735176) (lf 12819325083) (lf 12819325083)) (lf 13355992207901063725098) (lf 702645113813434392)) (node (node (lf 702645114753925252) (lf 15435907174) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1026932878448541828) (lf 828747003763834900) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136905708208312) (lf 94561624227851)) (node (node (lf 2080595991) (lf 119852807913526) (lf 2080595991) (lf 2080595991)) (node (lf 6375989323) (lf 101166210138144) (lf 6375989323) (lf 6375989323)) (lf 3195173) (lf 136348502523990))) (node (node (node (lf 4630618117) (lf 7527172387765978988572) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 8190984947447971807240) (lf 11879702699) (lf 11879702699)) (lf 107598678076773038304034852) (lf 3506533)) (node (node (lf 1695883) (lf 12885606464) (lf 1695883) (lf 1695883)) (node (lf 69823350956079) (lf 666609712812425228) (lf 69823350956079) (lf 69823350956079)) (lf 893033) (lf 1116976278524854283)) (node (node (lf 1253401) (lf 9150611975841031946284) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 882806691967041556) (lf 1646665) (lf 1646665)) (lf 3326211) (lf 9328836660)) (node (node (lf 87045020344130017658339344) (lf 918836587021303866) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14698569923) (lf 828759099465662500) (lf 14698569923) (lf 14698569923)) (lf 3391797) (lf 10200973336))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (node (lf 97318457409680) (lf 7453160220494521352200) (lf 97318457409680) (lf 97318457409680)) (lf 135805726957799) (lf 3391859)) (node (node (lf 270353) (lf 13690912844) (lf 270353) (lf 270353)) (node (lf 12953575601) (lf 828747003226963980) (lf 12953575601) (lf 12953575601)) (lf 2023635) (lf 11543830572)) (node (node (lf 828746454143238280) (lf 105561572507700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128106595147913) (lf 891795194289324054) (lf 128106595147913) (lf 128106595147913)) (lf 3326221) (lf 8456159243)) (node (node (lf 8338730055520019054755) (lf 1035933475868033088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136903761928345) (lf 1044936279760633894) (lf 136903761928345) (lf 136903761928345)) (lf 3350935) (lf 83566508015640))) (node (node (node (lf 7379382255801213173892) (lf 704564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34638307581975) (lf 999873890375434248) (lf 34638307581975) (lf 34638307581975)) (lf 1908841) (lf 3416479)) (node (node (lf 12013723795) (lf 1032278) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 909828289194442764) (lf 14161633475) (lf 14161633475)) (lf 8523800663) (lf 688139)) (node (node (lf 1286173) (lf 102260219002934) (lf 1286173) (lf 1286173)) (node (lf 981897982089117834) (lf 747682203089240090) (lf 981897982089117834) (lf 981897982089117834)) (lf 3490073) (lf 105560230330379)) (node (node (lf 126455045701766) (lf 8456585300) (lf 126455045701766) (lf 126455045701766)) (node (lf 69825498701911) (lf 891817192172601406) (lf 69825498701911) (lf 69825498701911)) (lf 3293511) (lf 10469408796))))) (node (node (node (node (node (lf 286725) (lf 10469687324) (lf 286725) (lf 286725)) (node (lf 6862972516324592599178) (lf 8486529214475047567450) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008928926708908190) (lf 909834889216999492) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369)) (node (node (lf 221195) (lf 868404) (lf 221195) (lf 221195)) (node (lf 16644571321) (lf 828753600028393480) (lf 16644571321) (lf 16644571321)) (lf 7047258185) (lf 3359103)) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 7305793435686459179020) (lf 55531042054213) (lf 55531042054213)) (lf 16712130791) (lf 15435874315)) (node (node (lf 1279039888305635348) (lf 1116994970222805046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7315496973) (lf 7305649328194964455450) (lf 7315496973) (lf 7315496973)) (lf 3277083) (lf 1035937874518523976))) (node (node (node (lf 1204363) (lf 837755296490635292) (lf 1204363) (lf 1204363)) (node (lf 11611234445) (lf 101166210834470) (lf 11611234445) (lf 11611234445)) (node (lf 6913024035) (lf 972886384317087812) (lf 6913024035) (lf 6913024035)) (lf 3318163)) (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (node (lf 1532077) (lf 7231979435594699227144) (lf 1532077) (lf 1532077)) (lf 7315742765) (lf 83572212269080)) (node (node (lf 1237015) (lf 981879282806980652) (lf 1237015) (lf 1237015)) (node (lf 56630687883331) (lf 855765297221861396) (lf 56630687883331) (lf 56630687883331)) (lf 1007675) (lf 94567328809004)) (node (node (lf 6375858207) (lf 8456421430) (lf 6375858207) (lf 6375858207)) (node (lf 14966972615) (lf 104465953177632) (lf 14966972615) (lf 14966972615)) (lf 3260711) (lf 123152416636939))) (node (node (node (lf 10000343173) (lf 1035913683047989276) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 972858892499451912) (lf 12819226795) (lf 12819226795)) (lf 1044961022799544484) (lf 3457383)) (node (node (lf 1695903) (lf 12885770304) (lf 1695903) (lf 1695903)) (node (lf 105565935583406) (lf 828743704692031500) (lf 105565935583406) (lf 105565935583406)) (lf 958563) (lf 85765396856843)) (node (node (lf 1261025489527685140) (lf 105557411676212) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4899528713) (lf 130854232948756) (lf 4899528713) (lf 4899528713)) (lf 3383707) (lf 102258474139659)) (node (node (lf 2617548835) (lf 8412697184591615311930) (lf 2617548835) (lf 2617548835)) (node (lf 12544308434414017740820) (lf 7231979450987862016036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3359031) (lf 112160387203096))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 7231817306008113594376) (lf 3959857203) (lf 3959857203)) (lf 131407143526599) (lf 3375481)) (node (node (lf 96766755176584) (lf 15301640276) (lf 96766755176584) (lf 96766755176584)) (node (lf 5033730115) (lf 855760899175350284) (lf 5033730115) (lf 5033730115)) (lf 135255098540210) (lf 1105974)) (node (node (lf 972878684850651272) (lf 125351037141044) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1044953874296258756) (lf 972874286601994262) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3293455) (lf 102260353220619)) (node (node (lf 94569074278532) (lf 1008916274136924232) (lf 94569074278532) (lf 94569074278532)) (node (lf 12765696389844703002698) (lf 7453340383171314171946) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522881) (lf 83568521297944)))) (node (node (node (node (lf 286739) (lf 126454307012636) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 1117018059967381604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843297) (lf 1044943977549987910) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 1269899) (lf 12885426230) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 7453232278088559411208) (lf 1531963) (lf 1531963)) (lf 136904835915977) (lf 3473791)) (node (node (lf 46732801155093) (lf 15033253984) (lf 46732801155093) (lf 46732801155093)) (node (lf 125907571876035) (lf 5682272796012252938260) (lf 125907571876035) (lf 125907571876035)) (lf 206716307161204) (lf 16643981323)) (node (node (lf 10537361549) (lf 105560230330422) (lf 10537361549) (lf 10537361549)) (node (lf 13758972044) (lf 8191120065332397817882) (lf 13758972044) (lf 13758972044)) (lf 3490077) (lf 123154362794068))) (node (node (node (lf 1597603) (lf 1008892084880850972) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 5682227753418909384712) (lf 1433647) (lf 1433647)) (node (lf 15369789603) (lf 1044953874094161990) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 1187979) (lf 125356808634426) (lf 1187979) (lf 1187979)) (node (lf 1417373) (lf 972886380290555912) (lf 1417373) (lf 1417373)) (lf 7315693645) (lf 900803497418096664)) (node (node (lf 84023517438318590189256710) (lf 7527136367765052981292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768159698950) (lf 828752501322055700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 14093884496544902398014) (lf 1026915279751708683)) (node (node (lf 12819095703) (lf 8456585270) (lf 12819095703) (lf 12819095703)) (node (lf 794701) (lf 1044939574134423584) (lf 794701) (lf 794701)) (lf 3375405) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 981870487788011548) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 6051207670890045292552) (lf 16040583343) (lf 16040583343)) (lf 57731273482311) (lf 3539307)) (node (node (lf 1140957193) (lf 13422477384) (lf 1140957193) (lf 1140957193)) (node (lf 105015844126878) (lf 7453151215494289850380) (lf 105015844126878) (lf 105015844126878)) (lf 1007699) (lf 85770967351324)) (node (node (lf 101715094462601) (lf 126450682740788) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729259970569) (lf 7305793440084505690132) (lf 57729259970569) (lf 57729259970569)) (lf 3260681) (lf 109960223064118)) (node (node (lf 11208532131) (lf 918839885556187200) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 828759099599880230) (lf 52232641372183) (lf 52232641372183)) (lf 3391803) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 11543756844) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691405347) (lf 747672307484590088) (lf 3691405347) (lf 3691405347)) (lf 131407143297191) (lf 3473785)) (node (node (lf 5570207763) (lf 1032276) (lf 5570207763) (lf 5570207763)) (node (lf 6644359235) (lf 828753600296828940) (lf 6644359235) (lf 6644359235)) (lf 958517) (lf 12483387450)) (node (node (lf 85232590831888008332066826) (lf 126450683002932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 1044936278686892054) (lf 1663051) (lf 1663051)) (lf 3227925) (lf 900825483422728203)) (node (node (lf 56628540203047) (lf 1008916276150272072) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410684874907) (lf 118759605272624) (lf 120410684874907) (lf 120410684874907)) (lf 3195205) (lf 981868287690965016)))) (node (node (node (node (lf 1106053) (lf 8043555121041219354652) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 666609718516678668) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101313240) (lf 1044957171689521246) (lf 15101313240) (lf 15101313240)) (lf 3359063)) (node (node (lf 80999653353768227677749252) (lf 14630469686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11585104751532957843482) (lf 7231916385199915925512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 136355080077512) (lf 1105931)) (node (node (lf 83418980732527781374738436) (lf 15301689444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840311429) (lf 972859992816402452) (lf 125907840311429) (lf 125907840311429)) (lf 136904835801273) (lf 1138814)) (node (node (lf 2214846487) (lf 112157300195382) (lf 2214846487) (lf 2214846487)) (node (lf 647239) (lf 972886381498515482) (lf 647239) (lf 647239)) (lf 3244321) (lf 8456405003))) (node (node (node (lf 2483101701) (lf 8043618171436002656284) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 828739306377019400) (lf 3154468903) (lf 3154468903)) (node (lf 57731139018789) (lf 130856380874826) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 1695889) (lf 12483280954) (lf 1695889) (lf 1695889)) (node (lf 69823350956091) (lf 8560289124092278980616) (lf 69823350956091) (lf 69823350956091)) (lf 16040706222) (lf 1008889888475185176)) (node (node (lf 83573018345606) (lf 8486484153190006341676) (lf 83573018345606) (lf 83573018345606)) (node (lf 1035937878814244998) (lf 7305658332095684329492) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3227907) (lf 105557411659787)) (node (node (lf 53328528777241) (lf 8486367067296275890234) (lf 53328528777241) (lf 53328528777241)) (node (lf 5839167571) (lf 6494019616045590200356) (lf 5839167571) (lf 5839167571)) (lf 3244337) (lf 8486204919017992585240))) (node (node (node (lf 13221798021) (lf 11543150636) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 828744803935240200) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 131407277777123) (lf 3457393)) (node (node (lf 3288473609) (lf 13422641224) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028256) (lf 1071938084570038284) (lf 175926223028256) (lf 175926223028256)) (lf 679987) (lf 1026906483658555403)) (node (node (lf 119307280490633) (lf 102263037575220) (lf 119307280490633) (lf 119307280490633)) (node (lf 110514274869385) (lf 7305604289999667413014) (lf 110514274869385) (lf 110514274869385)) (lf 3195149) (lf 9328836662)) (node (node (lf 15235080355) (lf 8486484164185122619456) (lf 15235080355) (lf 15235080355)) (node (lf 136904298930377) (lf 909828290939273254) (lf 136904298930377) (lf 136904298930377)) (lf 3522875) (lf 10201579544))) (node (node (node (lf 9740205143287027277830) (lf 13422362676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1387172460461588500) (lf 891787497707929608) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 9076843046387410583718) (lf 3219847)) (node (node (lf 12013707411) (lf 15435874390) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 7010555458514021908492) (lf 13624729795) (lf 13624729795)) (lf 8121147479) (lf 13422878792)) (node (node (lf 6862900449933387776138) (lf 8456585268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8043708269824413548682) (lf 8560181045397803286550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3277079) (lf 105558888153099)) (node (node (lf 88859811120685952352403462) (lf 126450683002964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1826911) (lf 972886382974910512) (lf 1826911) (lf 1826911)) (lf 3211591) (lf 8486511163792654336024)))) (node (node (node (node (lf 1597573) (lf 981870486713958428) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 108859503460384) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 1044953873557291070) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 6346382602072256233604) (lf 868406) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550758555) (lf 891813890416492552) (lf 12550758555) (lf 12550758555)) (lf 109412288167125515646877738) (lf 702645114081869848)) (node (node (lf 85772108734610) (lf 15436071014) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630279) (lf 7010456383720266088468) (lf 1630279) (lf 1630279)) (lf 136904768684216) (lf 94567328563244)) (node (node (lf 4228112411) (lf 126450682986550) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 891803990382395424) (lf 6375989319) (lf 6375989319)) (lf 3309861) (lf 9060728918))) (node (node (node (lf 2483200005) (lf 981870486714220572) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 666607513789169672) (lf 11879702695) (lf 11879702695)) (lf 128108474425541) (lf 3539301)) (node (node (lf 1302663) (lf 119859653066816) (lf 1302663) (lf 1302663)) (node (lf 34638576148527) (lf 6051198665889813790732) (lf 34638576148527) (lf 34638576148527)) (lf 7315726385) (lf 10469212171)) (node (node (lf 18143619768341) (lf 1035922479409578028) (lf 18143619768341) (lf 18143619768341)) (node (lf 4899528773) (lf 891813891221798932) (lf 4899528773) (lf 4899528773)) (lf 3350935) (lf 119856096297012)) (node (node (lf 87046200935750735069642768) (lf 981886979388637242) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698569875) (lf 7010555471708161441828) (lf 14698569875) (lf 14698569875)) (lf 3424565) (lf 10200989720))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (node (lf 864788446912544912) (lf 972859992011096072) (lf 864788446912544912) (lf 864788446912544912)) (lf 131407277777095) (lf 3424627)) (node (node (lf 401425) (lf 13691076684) (lf 401425) (lf 401425)) (node (lf 106115691389105) (lf 7010456379322219577356) (lf 106115691389105) (lf 106115691389105)) (lf 2023603) (lf 11543085067)) (node (node (lf 972861642219094152) (lf 112155823800372) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107668906181) (lf 118757322391574) (lf 128107668906181) (lf 128107668906181)) (lf 3162383) (lf 864793387331960843)) (node (node (lf 1351717) (lf 1116998269160849472) (lf 1351717) (lf 1351717)) (node (lf 136354476007624) (lf 130854233096230) (lf 136354476007624) (lf 136354476007624)) (lf 3375425) (lf 981868287690702872))) (node (node (node (lf 900799099506311300) (lf 14630469684) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578662) (lf 1044909887320227848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7047274597) (lf 3441021)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (node (lf 15235375299) (lf 7231979437793722482700) (lf 15235375299) (lf 15235375299)) (lf 8523800631) (lf 1106006)) (node (node (lf 18143888236565) (lf 102260353220662) (lf 18143888236565) (lf 18143888236565)) (node (lf 1679437) (lf 765696601867157530) (lf 1679437) (lf 1679437)) (lf 3522841) (lf 105561572507659)) (node (node (lf 126455515504774) (lf 1008926169741606998) (lf 126455515504774) (lf 126455515504774)) (node (lf 69825364451415) (lf 118760007991358) (lf 69825364451415) (lf 69825364451415)) (lf 3342663) (lf 10469425180))))) (node (node (node (node (node (lf 548869) (lf 119857237147676) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 1035951066711900256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123160269373598) (lf 118760410644548) (lf 123160269373598) (lf 123160269373598)) (lf 3342673)) (node (node (lf 352267) (lf 16643981364) (lf 352267) (lf 352267)) (node (lf 136352328261784) (lf 7010510420318724866056) (lf 136352328261784) (lf 136352328261784)) (lf 8121032777) (lf 3383707)) (node (node (lf 46732801122323) (lf 14630764634) (lf 46732801122323) (lf 46732801122323)) (node (lf 55531042086981) (lf 972886380558991372) (lf 55531042086981) (lf 55531042086981)) (lf 2039929) (lf 868363)) (node (node (lf 1279038238836817932) (lf 918839882200645686) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713566560397) (lf 828753601236353050) (lf 112713566560397) (lf 112713566560397)) (lf 3326235) (lf 109960223506504))) (node (node (node (lf 1335435) (lf 85767544553500) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1044939575007182910) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181459491) (lf 1044953873959944260) (lf 7181459491) (lf 7181459491)) (lf 3342687)) (node (node (lf 647199) (lf 12482936890) (lf 647199) (lf 647199)) (node (lf 1532061) (lf 7305766411889671651336) (lf 1532061) (lf 1532061)) (lf 893029) (lf 83571943850008)) (node (node (lf 47830836387863) (lf 837764092583657516) (lf 47830836387863) (lf 47830836387863)) (node (lf 98530627489893313900199942) (lf 891794094777696276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 208915397509228) (lf 94563771711499)) (node (node (lf 10671579287) (lf 1008926169741606966) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 108863999754272) (lf 16040714439) (lf 16040714439)) (lf 3309863) (lf 123153758814219))) (node (node (node (lf 11074084997) (lf 8265123215508996046876) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1071938084301602824) (lf 16040452267) (lf 16040452267)) (lf 125909249589412) (lf 3359083)) (node (node (lf 1695919) (lf 136352327729216) (lf 1695919) (lf 1695919)) (node (lf 105565935583390) (lf 7010429357724455305228) (lf 105565935583390) (lf 105565935583390)) (lf 974947) (lf 85771235524636)) (node (node (lf 1261025489527685128) (lf 5637586996) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 57729259986953) (lf 7231979442191768993812) (lf 57729259986953) (lf 57729259986953)) (lf 3178761) (lf 102263909990454)) (node (node (lf 2885984291) (lf 1035930177333149754) (lf 2885984291) (lf 2885984291)) (node (lf 1531287650685190164) (lf 7305766427282834440228) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3408183) (lf 10201235480))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (node (lf 3557187619) (lf 7305604282303086018568) (lf 3557187619) (lf 3557187619)) (lf 131407143526567) (lf 3408249)) (node (node (lf 1204243) (lf 15435874388) (lf 1204243) (lf 1204243)) (node (lf 5570601027) (lf 891789696731185164) (lf 5570601027) (lf 5570601027)) (lf 991349) (lf 442379)) (node (node (lf 1269787) (lf 126450682986548) (lf 1269787) (lf 1269787)) (node (lf 972888033719779464) (lf 855785094336987158) (lf 972888033719779464) (lf 972888033719779464)) (lf 3326223) (lf 1026922976333217803)) (node (node (lf 125355869642914) (lf 109959619199048) (lf 125355869642914) (lf 125355869642914)) (node (lf 12765696389844703002650) (lf 8191210146121038413866) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3547567) (lf 8486340027006813945880)))) (node (node (node (node (lf 548883) (lf 10469851164) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 101164197568520) (lf 1417261) (lf 1417261)) (node (lf 6510338081) (lf 130855172767814) (lf 6510338081) (lf 6510338081)) (lf 3473749)) (node (node (lf 1400971) (lf 13422362678) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 828755799051681800) (lf 34638576050203) (lf 34638576050203)) (lf 136904835899593) (lf 3506559)) (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907840311491) (lf 6272568606372032331796) (lf 125907840311491) (lf 125907840311491)) (lf 206716307144808) (lf 16644137080)) (node (node (lf 86321998758028) (lf 1116998268757737526) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758922892) (lf 1071961175254089754) (lf 13758922892) (lf 13758922892)) (lf 3522845) (lf 126452897726548))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047727132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 630578716770140168) (lf 3288719403) (lf 3288719403)) (node (lf 15504007363) (lf 130856380842054) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 1187975) (lf 126456320278586) (lf 1187975) (lf 1187975)) (node (lf 105565599924380) (lf 8191246156226359771144) (lf 105565599924380) (lf 105565599924380)) (lf 7315693613) (lf 83572212531224)) (node (node (lf 84023517546408279848181766) (lf 8043645201829859950636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 127007486189767) (lf 7010501419716539875348) (lf 127007486189767) (lf 127007486189767)) (lf 3162371) (lf 94566456066059)) (node (node (lf 14966579351) (lf 136347898544182) (lf 14966579351) (lf 14966579351)) (node (lf 794697) (lf 891820483057057824) (lf 794697) (lf 794697)) (lf 3457325) (lf 702645108377616408))) (node (node (node (lf 13221601413) (lf 9150566931048665137180) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 6124994647185017716744) (lf 1450033) (lf 1450033)) (lf 57731273252903) (lf 3285391)) (node (node (lf 2214731789) (lf 123158724870216) (lf 2214731789) (lf 2214731789)) (node (lf 1581121) (lf 972858892767887372) (lf 1581121) (lf 1581121)) (lf 1007667) (lf 85771235786780)) (node (node (lf 119307280507017) (lf 8456159284) (lf 119307280507017) (lf 119307280507017)) (node (lf 7047028745) (lf 972886381095862292) (lf 7047028745) (lf 7047028745)) (lf 3293449) (lf 9328820278)) (node (node (lf 11476967587) (lf 981890277923536960) (lf 11476967587) (lf 11476967587)) (node (lf 65426780905495) (lf 855785095410728998) (lf 65426780905495) (lf 65426780905495)) (lf 3440955) (lf 126454038577176))) (node (node (node (lf 9739988966106397196292) (lf 442420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1387172460461703204) (lf 792708304429383688) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 9076870068535266394310) (lf 3506553)) (node (node (lf 1812127763) (lf 14630469718) (lf 1812127763) (lf 1812127763)) (node (lf 97322144410151951708749891) (lf 828755799320117260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2023543) (lf 12886007872)) (node (node (lf 85232590957989897410068490) (lf 1035947767908483124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99739700883462732043010058) (lf 7231979443291280621590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3162391) (lf 105562176651328)) (node (node (lf 10846928735012479320070) (lf 1035937873914544200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 122060489244874) (lf 130854233178160) (lf 122060489244874) (lf 122060489244874)) (lf 3227973) (lf 1035911484024717336)))) (node (node (node (node (lf 1138821) (lf 85765531271196) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 666609718919331852) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843422) (lf 130857454469224) (lf 1843422) (lf 1843422)) (lf 3408215)) (node (node (lf 81000833945388945089052676) (lf 15033172022) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104749883086422042) (lf 7453277314084833198088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 13355992207901063921738) (lf 112159246352395)) (node (node (lf 86321931657349) (lf 136354743648356) (lf 86321931657349) (lf 86321931657349)) (node (lf 918844288368394372) (lf 6125012668180596998164) (lf 918844288368394372) (lf 918844288368394372)) (lf 136905708339416) (lf 94561490010123)) (node (node (lf 4228128799) (lf 112158642372662) (lf 4228128799) (lf 4228128799)) (node (lf 778319) (lf 1071978767440396314) (lf 778319) (lf 778319)) (lf 3277089) (lf 119856096297046))) (node (node (node (lf 4630585349) (lf 864776895999770652) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 7231754255613330292744) (lf 4228243499) (lf 4228243499)) (node (lf 107598678076773038304280644) (lf 130857454731368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 1302667) (lf 109964048269376) (lf 1302667) (lf 1302667)) (node (lf 35738356211759) (lf 5534689831825006821388) (lf 35738356211759) (lf 35738356211759)) (lf 131407076245678) (lf 1035911486239457304)) (node (node (lf 86871620378758) (lf 9150566939844758159404) (lf 86871620378758) (lf 86871620378758)) (node (lf 1035941177416278150) (lf 7305676346494193844244) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3293443) (lf 9328820276)) (node (node (lf 53330676293661) (lf 9150449853951027707962) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107603027) (lf 828755800930730020) (lf 6107603027) (lf 6107603027)) (lf 3309873) (lf 702645113209454616))) (node (node (node (lf 1105927) (lf 11543167020) (lf 1105927) (lf 1105927)) (node (lf 864788446912544912) (lf 7231799291609604079624) (lf 864788446912544912) (lf 864788446912544912)) (lf 128108608643271) (lf 3482023)) (node (node (lf 139273) (lf 136352864600136) (lf 139273) (lf 139273)) (node (lf 175926222913568) (lf 1071939184081682444) (lf 175926222913568) (lf 175926222913568)) (lf 111830139851395718072385586) (lf 85769020735499)) (node (node (lf 119309428007061) (lf 105558753935412) (lf 119309428007061) (lf 119309428007061)) (node (lf 128107668906183) (lf 747680004065984534) (lf 128107668906183) (lf 128107668906183)) (lf 3244301) (lf 123154362794038)) (node (node (lf 12013887651) (lf 9150566950839874437184) (lf 12013887651) (lf 12013887651)) (node (lf 123709622395033) (lf 118759605190694) (lf 123709622395033) (lf 123709622395033)) (lf 3244351) (lf 7527046284777389129752))) (node (node (node (lf 110510650499205) (lf 13690830900) (lf 110510650499205) (lf 110510650499205)) (node (lf 34638307680279) (lf 909801896485847048) (lf 34638307680279) (lf 34638307680279)) (lf 9076870068535266164902) (lf 3375485)) (node (node (lf 14161191059) (lf 868438) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 855785093665898508) (lf 14161600707) (lf 14161600707)) (lf 8121147447) (lf 13422362635)) (node (node (lf 8043492070650799079562) (lf 864793387331960886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 927853687049044106) (lf 999917874599149590) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293463) (lf 1008911876090232843)) (node (node (lf 95668720124038) (lf 119853881704532) (lf 95668720124038) (lf 95668720124038)) (node (lf 53332690034775) (lf 130856380661808) (lf 53332690034775) (lf 53332690034775)) (lf 3227975) (lf 1035911485635477528)))) (node (node (node (node (lf 1204359) (lf 1008892084880834588) (lf 1204359) (lf 1204359)) (node (lf 11879686315) (lf 108859906113568) (lf 11879686315) (lf 11879686315)) (node (lf 7181475939) (lf 130856380776510) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 7526974222789667537028) (lf 16643981366) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015911211163) (lf 909828288926007304) (lf 105015911211163) (lf 105015911211163)) (lf 893035) (lf 10201653272)) (node (node (lf 83572884127876) (lf 16643981418) (lf 83572884127876) (lf 83572884127876)) (node (lf 47833655337027) (lf 7305604288900155785236) (lf 47833655337027) (lf 47833655337027)) (lf 1040507) (lf 837764092583575563)) (node (node (lf 6375596059) (lf 8456405046) (lf 6375596059) (lf 6375596059)) (node (lf 13893198023) (lf 891806189405683744) (lf 13893198023) (lf 13893198023)) (lf 3162407) (lf 8456421387))) (node (node (node (lf 4630683653) (lf 1008892084881096732) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 828743704423596040) (lf 12819243183) (lf 12819243183)) (lf 128108474179749) (lf 3359079)) (node (node (lf 1433735) (lf 123158187999296) (lf 1433735) (lf 1433735)) (node (lf 69823216705591) (lf 6124985642184786214924) (lf 69823216705591) (lf 69823216705591)) (lf 892977) (lf 10470121500)) (node (node (lf 13745439023113) (lf 1116987273641803820) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 118759605043220) (lf 57729259987013) (lf 57729259987013)) (lf 3449251) (lf 126452897726516)) (node (node (lf 87046201075363972919787536) (lf 1035930175722389562) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734814781461) (lf 972874287541518372) (lf 46734814781461) (lf 46734814781461)) (lf 3473717) (lf 102264782405656))) (node (node (node (lf 581639) (lf 11543412780) (lf 581639) (lf 581639)) (node (lf 105564995960976) (lf 8559964864919107715080) (lf 105564995960976) (lf 105564995960976)) (lf 131407277777063) (lf 3473779)) (node (node (lf 9731940489) (lf 704596) (lf 9731940489) (lf 9731940489)) (node (lf 12953526449) (lf 7305604284502109274124) (lf 12953526449) (lf 12953526449)) (lf 1859795) (lf 1105972)) (node (node (lf 972878684850667668) (lf 112155958018100) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 119310502109321) (lf 999881586956828694) (lf 119310502109321) (lf 119310502109321)) (lf 3211535) (lf 900822184887795723)) (node (node (lf 55528894275619) (lf 8265060189303468556360) (lf 55528894275619) (lf 55528894275619)) (node (lf 123159866572952) (lf 828759099868315690) (lf 123159866572952) (lf 123159866572952)) (lf 3408193) (lf 1035911484024455192))) (node (node (node (lf 900803497552822404) (lf 15033172020) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11437512784544503578646) (lf 130851010773000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8121032807) (lf 3473789)) (node (node (lf 12013756563) (lf 125358956118106) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 7453340366678639755276) (lf 1613893) (lf 1613893)) (lf 7986798679) (lf 15033491552)) (node (node (lf 18143888236557) (lf 981886979388424246) (lf 18143888236557) (lf 18143888236557)) (node (lf 5167996997) (lf 101165404782618) (lf 5167996997) (lf 5167996997)) (lf 3162395) (lf 109960223178824)) (node (node (lf 58827831877675) (lf 119853881704534) (lf 58827831877675) (lf 58827831877675)) (node (lf 69825364418639) (lf 1044939579503476798) (lf 69825364418639) (lf 69825364418639)) (lf 3162443) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p19740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135e33084d68bd3197c26b453b8cb2135a177c5e905dd004e29d80128a6f14dc00945358a6a004a299c533002514be2978012994301746504cbf81de016c65f4d41832635026a2c0df008632e2673c4ed19cd14b628f852c98e7023c6394c6f811e31ba1bac09106e9028604580a086ef02441bb41fb80ca07ea0fcc06503f10836047820c840b023c1024207811e081a104c08f0411082e047820a8667019c199413980c604e203dc06100f502060308080813f022c04f409d81160272099c063026501f6030807c82ef02340bb4175811a05d219ac06706690cde033833698b30bd462c4c4d808e31326a1c13b19d9350604280eb02fa05aa2d7c6570b5d336606a8cd8826f018c09b4d3f84660364168825499e704ec141433980ce0ce22ebc5730bad176631285d8995f06846574c6b808e31aa03cc04500f115fe339857e8b4f004c67985a683ef019401481f69a7b03a409e812a9933019464c4c45811e311225cc2470971158e030804700f902ae2b180aa9a770d6c03e453d8052008409c41498a7a026203cc14900f134e6120825e9a1b0ea46864d37810e337269ac5f30a8d07ce0f980aa994308d465046018cea18021bcc09106f1157602c80ab0aba19cc2a38073000a328a665c0ab199604b21bdc09106f534ce1a583b09a6309ec65741fd80ca07f22b0c561015534be12384b48ac315842a580728acf159c0554d2d841e096a695c059028204b2694c0b10186096a693c2b3037534962a586049a47030c05e81f69a4315740554ca3994607c232dc67b0cb6135a68fc2b51115346602c8d189a3b031406184b48b6b152c2da4d1b81a601d602c80749a3300d40374d178282034c1188cae9a2b112c25c4ccf859e097a662c0c50186117c25c4caf80b2331431285a703de00340028cae998b01642a78577199d07ce66281f29967004c0558cb30a6516ae31285aa9a27018c0d781328bdf198c2f7413580c604d22fec5db0bf9344616e825e9a1f03c408f4d0d848212d229ec53d0155342e09d82889a13013411181cf03c9157e2af80aa996b0a3c0558cb502d515ae019805901a605f4038856b0225341e67a82d69a0b038412b4d0399c206ea680c54b0aad080e147820299d701946754cff810e080a67ec2b505a533ee34485cd8cf6173267cc6070bb6156a67bc23d04bd332604580e1044e332267ac6690bc133ce312853699e3089c12d450b8a1633be29386670cf619e2676c06301e204d2675c23d193119a633586688acb15940554ce98c3618c4347460b8cf6182a644c4ed04ca09c22e5c2d31912172a296c4fb07f614b2673c26504dd339613582bf052515ae2b586750a9116a633985a898d3011c6344ce3818a031c16645a38cc6168a670c5950a97198c2a54cd980ba336266fc1410375337602d80ab199604c266dc6870b953366019806e8aab19d42aa4c4789ae149c623865899af15142964cd5987e18ca668c439194f135c65386329993013404e4cc59992168a2fdc05d19a1167e0c9817f0156025c29ec55d0ce6154a29cc5fd015614f42b345318b3e169c29885390a8e17ec6624cd38ac202aa662ccc500e517de33185f699a307240f84ccf80de000c0954ccd999602aa663ccc7015515ce3318572999715cc664c6630ac1331e2b18c65025516de29c85b6998b001c194456f8ce615ba661c05b006a034c0a08c9f80de02ac64f8546998301940fb45858c9e1612655ccab0b3d32fe0cd812a997b122c0f44cbb8ce6167a65cc06100f1160633a8580996f0e8420545f38ce617ca65ac581196719d42af4cb18b2206f22bac5750c9e1692657c12b00de32b62b78cab8ce6151a654c6750ad5329e343865883d7023c0f54ca58a72169a651c5a7015614e42b241eb848a08220f3c1e7003607aa650c1c903dd16ce12a80ab0b66327e339855c993b02c405982cc993701941248c99839a07da03fc06100fd195626185418a82195264bc06705e20cd2342c01d005a079233bc52b0a8b1a142a282c78cee149a0bcc08d02f10b161d2841283ab0b1c06182c483a7074c0ea84e4992b06d42084c938cce16ee33d85ba8a7f19a429f85e105a5324627583b50785323e27f832307a132360638408991732042084c898a8a1772316c41109d60ed4316857b0785321e27e852c990b06e416a4c838bba171634385c49903182c33d862a98ff147c29645bd8b7a0b5429f85e098fb1a1434385b898f709c462dc52718b616f2286c4e70a191836094827e8af719ac30645438a8615ea32ec53f0b9209fa30fc4d70c3e19ac32e4c7987a231de30486158d0e185263ac66b0b7931ce0ec8247040d31c6281812907a531be122820498db13ac1da83c098d70184071807898d301841b1807e880f0bd42034c6781220e7c17a837a8663019c1984c658c9e15d2631c33308af115c23084e498c306bc09c4c5f894e13a421d8c5d8a4e18dc62dc66b0cf93166033839f0661315e1d480c898ab00ac0904c5387aa1472628c4950922313e282851a989b0184071807c989701841b0807c880f02441cf83748807101c06284029893149c16986790cf6177a30ec3e50a4e1874623c6870ced311612382088c6b19ec31a4c438a4e16bc32b867e9883199461fc6870d0930f627384f50a1930ee27384f70a1930e6292826b05660a42284c4e70a11) (ReplayFast.packedGroup 6 0x23435787630e6e09ac13885b90b8a1e2c28181290e7a09fa0b4c6bf0dda00941408017023202e40138cc11b160ecc359826b011e023439d82710b72336c39e812904f61e5c0b48b168e7b2c3c1478b0c8e77023439e873b02d204a45864cdb84d6171466d829302d21e5c6ffc5030c191ace135808d0d4a1acc13881690b722c3458b8cdb04f60a4a1d9c091011a0fcc1d9826b1bf21b8a6fec5c10c220f0a6fdc5030252042c1e98c77078537e61e18df784e237d62e186129bdb022c0128017011a047c0c74d8b816e009409c445588aa13925c0c6450ba1195632a865e9633197c31c843695b3022c047808d15b22df40c18b18964b0e646c542918a4a0a42572c08b011a2b7656e8ded164a0604572465d8cba1a2a56ecadd17012c762e18b1c9be7009400b81209be3150432f4da39b4619626f7cdb707812c76338850895bb2c740c18adc9bdb05f40bf8ac69bd7013c05042c7898e13441e84291894a07fc1638cdb0521075e0eb81d909c937a6043822f0ac9379e02e81c50a5d37960778cca834b08e40d28cd29bc706a414f81749bc313e42954c078696301a6efc3a7066d377611d821d039e08126e2c4a71b89376e1c0837f159137662738cef1875375e1298c489b0b36141934d35872a0d1469a832a9bab00c41c080969ba711b40fc4dd1833603bc0b546238bca188a6e7c08f048a03226e6c0e901de2ae26e5c5330a91332e02d8cca9b93084c0e48cfe9b7b02d405984b49b3f069c07c8138999b0e7c6de412f832a33340974c6f83520a7c6cf4261853e31ba070c0e10141096613080b304b1178663a85e09b8f221c24188809b8b107421c4dc3876a370a668c41d19a1370e29683c30af61a2a091c3d9082904760918019023937061d484b69b7f0a0428d4dbd85ea0cca6ddc58f030d36e628b84d9088536de30886789b6b0ed430583c09b67127c24d4db1856a0a526d7c263057209fa6d6c65f0c8a12726d5c6270b5936a62e78c751911369e6d383c2885b10b40174da78c223696337850c9b4715ec1e14da189e214326cfc24505913676333850c9b3710b4215802e9b3333d416a421984a608626cbc10f030d0a5e163826519b60a5a6cac265052d192633486489b2733bc2864d918cd214326b4c01903c918fe1788351066117a6229863f0bd102560dd8d690129363e027809e9b1b15542fa4d8b85d60d1c6c4c3291a6b34d403942c184660b44160434d806e03541a680728bb308cc16885650bb20b026c3c03706820ca46c2cd3500e1360e021809e9b03069c07c81749aff038c625c049189535f60d0827b02550266068803b070602622d3c5a703e132d61f1840488d300ac07a80f706721196232846909c90be617c82f709c932ae043823719690b6e65581f084bb0b6c12e4d7b86b201ea6bcc3970bfd35de03181ad019135d6018834b070601c4680cd01012d35ce07181529ae3006465c4153808a054a62bc1b118ad35be17183269adb03c409c4d6b837a025c6b4c5550b25359e1d48d5298af093462b4d65874a0cda6b1c56d0aad35861d283309abf0e0c04b4d5d86be01fa6adc02d03d134ae21f8d2a9ab3145422584929aaf17fc2b385470bfa01cc00383269aab0f340984cb18bfe32c26a9c24d096d35460bd812082a7054c65c4d4f85e20ce26a6c44b0671352e1d382f1066535262278d4785c60ca269ec3a7019134ee18883889a67129c3184d2b85e20d4c18c4d21994215d465f4d17887e0c62672c3d10c36135a66bc1ad026d330e2a580749947152c0374c8785e20c62631c5e505a9318612682ca8a8b15142944c55808a32e2343c141197d1a0e28a84928d03007462a41498106052233fc05d194507ce02e81f28cfb147c66b459f819e167a33dc06718c514c602f85308ceb06546614203810e080a339c0d71a6515ae075856a8cd7065469e466380ce34ea330c1951a55195e0ca8d168c9f1494672464b8a3e321a323c06318c101ce02c807280df0164037407180b201c224dc52109351276290849c8933148424c44978a42125a1f2c52307c905ae042816a83df01740f74099810602620b6c08502d905be042816e8653017c1944095810602521b8c08906e10c9e02f8326865b017c196432b80be0caa0fac05d03e907c602e81f08263016c098412d80b604b2097c05b025d04ae02d812a86df02241b740978106025a139c4ed04e509c6276827084eb13b413a43c789d60f1a1e2c4eb07890f0e27583c284df13b413745298a3e14a2148c52505210f9e29183e6852f149414b42958a4a0a52149c5250525143e273850e878313ac1e0452b8a3e14aa21dc4e9087510de2748436887313a421c407980c601e2321c66b0c85186633586188b9319ac2e446378cd618da318c67b0cc1162633d85888a6b198c29a456d8cc615b22ffc6731a4114be339852e8bcf19cc2ff45e58bce17922eac5e70ba9170e2f385c28b63179c2d8458f8bce163a2bec5e70af918be318862e8c3718c430d46118c6218422c6c6310b19191632b864a8c7f195c32246398cae18e229dc6870a750bbe34382ee8c4f1a1c32346258d0e18fa2edc5db0c4d181e2ed86068be3176c2f8459d8c4a16722cbc64f0b2d14ce33a85328bdb19d42f6459b8cea166a293c6830a4d19e634085268cc319e4293465f8cfe149a32cc67d0a4d)) (q (ReplayFast.packedGroup 6 0x332c2a3800300dd10ee0e4867e86cf12bc0f082750b7e10ea157c2350bf5055e0ab841b0e010976533821f854a05d20c5cb1d0d65055e1578a4114860d0c05f80af00ca018c0308e190276055c5428a5514e2062c53180ef06ce08d411c8231151e2a64549821f04b90d9e19e806115360cec0118015062e0df41b38065150a2a8c5598a81038a036c0318a55032a0e5466583230cfd2c4e05f80af04b5290e52082af00ce01845218a9c94830abc1d7806714822c4c58f8157156a005419d80d300ce018c00f8345069e2da4606819515662f0c68c854d0b2e35440de4b1f9c320aba589c06714860d145d34a47868a2eba521c1571c31290600f80150276047a394c2ad0e5112d62658270855f12d4033806114860d3c5a880d71482018c5898065166a0ebc19d80af00460054593819502822acc18c8b31086600d40e28d190a9215342cd859703c606f40df820f02f60b3c157809d159605fc10a8b1f053a2cda25ac34500c2291c06080bf096912562148442892712542498429088d167e042859e88ef08e4698447388ee13642394adf832a2dea559c023002a345a0c5c01f002a062c090443f887e3572557c031012e2a7e65185568c73060c31c4a5f94be2e0c0c08ae694bf060c0be8ade946b019c0318b5b027e2c9a097c27b047204ba04dc09b071d28b619d87a3858e0f723d0c19b1bc91e0633385bb04dd1dfe3bf8a2f030229823bfc18302fa28b234bc1e1095e10ea31cc0971ac604521b3c0610106022434b8a35070e2a7a163c3670c7214541634749956a2a7235bc01f002a04ec08f8b588c7318e435b87490f0204fc0a0813b06ce019c03083df06d20bfc37f86f9076a322c1e247498f021adc31c813f02821d2403380610efe1e641b4878905fe104464083c6802300440028d888c7302f431c86b70182018c70b840916bd1e0631c86b700c601843c08e1714951e066f686b68e9318e435b87810e12382c3c681290e911e36033806300c2297c1a18a588f03019c031834f068a2dd40a08bb08e13019c0308a7d068629d235bc6b70e030ebc37f46b786ce1a7c1ed86f48c732acc31c82810d3d18e65598367058e14642828e1d0e1218e46058065155e2f6231cc78507b61ada1b5c03700e20c2c2f68548858f1c041b38b770dea0b1c2448701020a18e41b583af0f190dae1d7836a8c730d2c5a6460f876a323a1b5c7990f460ed46478c7707890b1e011801506ce1c045bb8319020a11ec030836b0f021e343d08305094e1e641da83c50c1e182431c8615086e0b1c1a28a9a86d70dac5bbc01f002a0f6c08f470186ce2ddc66d83db00ce008c00a870106322ad437a4b7795660d9c5bb83db0d3d2dde559806300c22ddc0ad86ac96ef01840118015169a2a6c3808318969b019c030833d153929060338a41068a0d2c5a64a4180ce0184521833d14812d66031806116b12ad61a2834b18051c0638086fe95671b9464186fc955f113c60a470980ce01843848c31069e2aba384c34506862ad21b3ce1d06cd1c06247836b875e1bd21b3c06700c601845598b7718560d1403380610dfa1bd41e5836b06ce123c246847b05fe1c0438184a7083a10dc31d87090df1361e1718d869c3b030405e840899b7336c37e4b598aea2d6451f806300c2386e09e8a5496b3018c2ba806114e115d62ba814102862c422bacb23027e2d62098c1f50aea04c270cc01f002a047a70bc6ff03721bba70ac0c1017e019c03285051c2712d423b4c0b80ce302a708c2b90c96383e16987578bca1a423a4c75703721d22706c5bb04e1382e3cc81b90ee538266dd83189c0f0c8c37e4e05817e02bc12f4257843a095a6facdf51911380e13d86a69c031adc35683230d6137ce34f8ded8dfa04a43724dbb80ce01946c5c42908e9357600a802103d1336e372869f19071b7c37c8c71876a316c63b8c7098b704346484b2186c60202003c54d0bf20d14193800700e10b060cb82c0963708c433f45318a6207c258bcc8305a9076e26f84e303b52c3e0d3814f02652c3602180df00f52bd60248d5c95df0e9c199437585e60dd2570c1d319812b66153809c8f2f066c07781308f170fac2034763846a07d218dc05306351d5607e81388e9f037c03e46218c8a18823a3c06300c2057239ec06503f2009c06446ed808a01fa139c4d304e5132620f8436892f13242658df8891710a424543138842125a186c30d062600ba1d9c2b905a902ee27683b2802f1bb400b80b9016e0b3405d80b90dd21c5415f84b518011cee282851885b70b6c039473789ce364a398c10b1921122e24584408e4b09ac15f82908e3b085c57747198122022c1c6470f987e14aa26bc4d70e1318441e046c38c22135a0b4cb23163605fc5624017802e1c3c0b486ed05521c74155826b09ee1c943618719021e1b3e13885c30ce214322dfc6390b7d1b1e131810904e11ace13182708d5f022c046818e82d305a437646a59b76149a34ec21504222bd21d9cc5b19cd09fe5758213177905a61558df30d7e05a40ff870882d3023c56c816902fe0604590416995b2022c0478ac102fa2b8200bc2811bda005a08cc3b70785005e1408119002e1d1c398874f04ca09c42e0861119221d5208cc11902d21a9408786ae82d3042c084873682331a74363810d0d9d005e0b480250502005c08c8d8b011e) (ReplayFast.packedGroup 6 0x186c0e5833b00261a6c30d822302ae0b6414d813f0046005418c832d1b76144c1f0432d80ca0184190832d089e29b2196c78f021a1cfa190c06114f90b660ab813d0537004c34d861b04460cec01180150536144c7048e008537004c19d83e10d350a2e2948c410a1909e601c8a628397145400982d6825f071458d409585be0a2a009c493012a004c049833b0046005414d40138446055c30d86d9092601940308013163a2a3451883af011204bc5518a82825f01840328a6d027602fc05e812f04662a1c2d582d9059104be0ca80e9017e02f4032806100ae28740df82cf05a20b2c543401382ae088c30d86d9012a124c19d80e900c2015c0978a770e12004c04482eb15662a8c1918a6b14de00f40e282310b4d04be19d80950046005434d877f062e0df40ab82230db2124c1c683d9081a0d0c1ca813b01d201840978323063e0f341e783cb065a0f040e58089010a087c53441cb81b606541ca80e900c2015c2b28321143a331c6528601037a09e425f817d163617ec0e583e71422284c62343e786de0dc41f3862109310f060ab82230c361b6424980db032a0e5409d80e900ae0f040448321143a331c30081bf037a09ec1b7817d05a6188c1f343c180c22a8c54b432d8446055c074869b027602541ca83430efe0f6409783cb079e0bfc11c823104460d0c19687930782127c3d543c1898636d4329432d8a12199c33686710c1615042f284c309560b4c1e0872305521dba097c0db032a103402b86990f3604b42b9812f1996165411881bf0a7e143a009c33b072a03a406080bf00c2015c53b870901120bac5598a6b007a071400985fd065a345453f477f84461a6c19d83af0f320f343d1470186fa0c5a249c0950676008c00a83170c362a8c34a8095070e0df436c822302ae01842498a6f145e0e5438480dd0e02068c0cd8a7b14c20fac5474701807201840328a6d0462015c0a48217087e29aa249c095070e0df436c813b02ae03a411180bd00ca018402b801f032a1c045188a33072a036c1d78231092628741e681bd147605ec3bf83eb02ed1c060ca813b02ae00e406783af14c516ae0578015054a2b62249c19501b2332a190c5710642157a04ac2230db21c040308095152a08c434d861b156203645548515032a04ec0ab80e90676015c50f8a370b560cf41d781bf143a021c5488d09092516ae111839500c21b6404a8223152a2ac416882cf143e28dc380823101b2065409d8157017a02bc02b801f002a0cf41d78aa5145a06f40bd817d013a299410781751bc60a3454881c919fe16ac6f44a2d832a03a40308057143a021c0428a9118de299250fc2230db21c040308095152a08c455880d9032a04ec0ab80e900ae020c0c18a1d075e06f250ec5950b2215cc2ff8321864204b204ac6d90d36186c09d822302ae0cec0308ab11552065428a8b131c0a124c10782cf044e28dc01c8183019e0252380c06500c20cf454446d9868a088a34dc157020a1d1c34d8157027e1a7a35ac10f0f111a6e34d806102ae0414031815d075e106c35a469b80c2055c09e8a788c37055c0828b5900c2055c031810502b61a7a2cec59d03c5166e0d183cd02590b5e19d83e084bb094c16b422380ce186c5d3822315462e82111c15700ce018c30d8b5b01d201945ce810504ba28d405e801f19b208c42a385a90ade35f45d5869b02f6088c5738a5f1bc605d45cf828d1b91088e0ab825d0c36019c5d3869b02f6018c5ad80e9020a28d40328b9d19b2151c2b78d7d0a9e16dc2a4859b197608c406a8033067602bc00a809d041e095416a85e504460d3c5d8422380ca019c5ce8a35143a287c03080630db22e64111869f173e05746ac85fa8db3083c0e281e30d9b129c293469b80ce041451a8065173a33642a4859b0aaa00cc0328067173a035419d80bf015e008c00a802106960d3c5238bb115660c5c18c8b9906fa10cc0e2809703c62b9c1078211013a2e7c15382048c3709740ab8067067602bc0328063002a1c0420b861b0d9a05ec0be834b0d36297c5c48b91013e02741c3822504522e4c5c58b8501120e4c5aa82350ce91b3612e815702861c0420b861b081a034c019833b00ce018c1a5869b00de15342cb81bd032a064c5aa469b80ce008c00a8a8f043e0fac14d8b048c371c0420b83f5083609740ab8143020a0cec05e8023003e005404981830c360a9c0c7817907d60e341a583170306050c069806718460e04557461b8d360f6436686d10db20ed427a83d10c3636922c9c3af0da5087e05e80af003e00540c6821f01390b0e0c180cf012d0a6e1c6831684bb0184033815700c6296412e813d14e909760ab806100ce2a74516840d14ea036c030806700c629640ca80e900ca2a2c05f80bd04ba06f42ca85930ae616046be8aa705b20b0c146829b1a82299a12ec06700c2060c51c80bd015e019c030801f002a05ec0be825d0139298e0c18d6a8c7300e40678638945b01840338a7514c6019c0308a2d15592ac6033806114e60cf453a4aa980ce01845558aa906922ac2555c343067a2aaa51bc33d146d2a5619e8a9495370cf454d4b3180c6018419e8a568caf09ec32b4b1f8852110258ec06500c2036c5364aa385be3812549c2b91bc12a3e05e801f02f20a9c0bb4a818b8609d2531c40f0dfd290e2848c9304e1290606a82310bfe))) (q (q (ReplayFast.packedGroup 6 0xa5e276829692fb0ad415c897c966f014c08f4b3585720ad44c24b318b921a2a58fc0f501ee139258ec10d0c592c6e244850508e924e649c84f296270ad46f04b0f856a21c24a8c945057e2542582c0b301620b2a4fdc51f0a4227ea555c1e110bd14a627d8aab0a512b662828ad895cf0f6420d4ad987aa2ace246851695630f646df4aaf87aa106a469c3d9050510be27388d2853b10bc14e4aad89f604a42d58aab99d20f4a554c4f509ee268249fc4af094224fa525ccf907611c3e27b8a4a8ca31c3c32846378c6e17ea4a4c1e110d924a627d84fd125124e663e8a2c8d2f13ec27e89488b63127c49c44c98a42132210dc1e10d2e086c2d8863c8bc332142f08270954f16ec2bc440587421012552c0671a792a8e0868a7c952f04346fb4a958396304a2f1c50d188214aa2a0c5410bc52a461d68876951f03f409a4a8d84a622e2545c13d08212a2612988bc950f37c42614a83860628c2540c3fb0f1d130e12984c2945f04345174a7f87420dda53ec26314cd29960e78a6494f714bc2f5830a94ef07742224a7588521112539c01b005a0c5a0e0c4fd038129be00986ac94db01840b14a6b87f631c224ccb6b17ae2a845f68b3f17fa08e413d813f01aa32ba210c421093129a624388748a1f139c2874a6789da31ea532c23b040d298e1fd84fb0a512986707852a88e311d42388a5f874e0cc252dc4f30572383a509c4f7142529362918a4c94b30fec64a49398956129c49c4a57809602721f2c3b907c9294e0f088648f4704240d987a284e731d4139450b89ce142a097c0d9025d294615c8c48899331742644a4f821a0f0a526c3b71461292e131865b1b39292608686d2948f06dc3d147e182161f8251dc3cd15a128e66fb83c6946f04bc55f4a1d943a18ea216c3b51bf90c562248443062a10b22dfc5bf04e928d61da8a339bfa1aca518c4eb1bdd19e62758a310cf11e063c08c3a9463184462d4a2f9bee316a2bec1290c2615f40a24a2d84c609ba515ca810a4d287e08786d3892e1b4a3d1c2b90f45287630883c68b830f745eb43c58b82170c3088527099a0f12509c4ed1b2518b61fd862c94230bd41cf837692eb318c348443998ba10e23c0c2630f01245e06282ca8e130ae438448d389ea364a3dbc02900560834063837a895b030c06284ac859309140d482c88f6300ac00e811e8f57341c28644f389fa0ae429544ad841a00b41bd431389e612b4189448b8622122a0bbc1a701f205da369c50d0cce16ec30586d28f4716f435944b58c6219643338c75096a14223c6c48908521e323ccc489163d1e4e6db83c48f1f13e4294478d8a0a11ba3bfc10f021a1eda3b7c10f021a1ec23b1cc0715411d3e00e81e88e530ed4394443f887e058a39fc10f19211ca627a8da68e47170c35947099b3230ea351c15b0d451a76274869c8db303cc090469d8a42128434e46d38786135413842978a4a0a5a34ec41f1b591a6e275810f0d49143e677850e8d3313c427b894e8cdb147c29089748cd706746554279819e09e2331c4f908a1001e06b800684ff1a7413f41a580ba0692329c0d71a6911a61d3846889671384259464981a2357a311c3b51bf518860688d74840708dc101456b828615aa14dc39305350b0e01c82c28c3703e45874313893e0c4a2fdc47d1b8916ae15c864a8b4f06c463045a180b619aa2c9c0e30cc51596021874e8a7f02140438d948a630ea412380c88a270e9431f4187830e043c3c844b983c2086a259c2a1054a31ca258c1cd03f512b6324850c8927050423b4453995a01c221fc1371ada05921f3c2111a7d0f061d184b880230044298436f83921d8a190c48506410cfe23f88d2865b2344190c487122d0b660e2823903dd0b5e06f8d82853b10c4017429b85ca0dfc1b74225859a0a8c165422388ba2bba020c041069210d4185421f8ff2202c0f087fa839712c406384b2838314ac34585c90c8609f4269845282930b8c1ca8383007602640a48557024e17dc193415780920d8403d4147810201fc05a80ed803a0cc204ac4ad086d008e1318c468027018c011801302ae0254030810502ba2d740a1869e812b018c0308a5c8047004c111802305fe0d0459840238046018c030801304460d145258a5700c2004c0318065149e186c1118157072a1e341d780db087e293401e81c51546294c11880ed1456087c04a8a49055a05f436940ed875e055c0c182170e52164a04ac095015e018c0308057002a087c0508a49070e03ac52d8a4b05d6064c6594095817e018c0308021010e020c0428a5114562924112829d0409008e00986d900c601843c682230396008c21f8a4c8047018c00980610db2186c11181cb0f1a14540ab8023012a294c06e8343072a01945278057007a071434f870b0d2a1bf41188323063e13d458d81f10a121684332866f0a6618542a180ed028e06641e940238f1a0cec206806300c2008c00a8a4b06320c5c559843306fa29340e08aa314a50706030806300ca293c0e2813b04620a6c030806300ca293c0e2803d01b602bc00a85530b22166416181e31456083c129809d02f6070214dccbb1c0e07c20e5c3451661004e11183450396004c34d81570c36088c14d813d05ae018428a8321067e29ca14dc1cb00261a6c30d822300c20a6c35c851515550a6e009869b0676141c1f041cb8d36) (ReplayFast.packedGroup 6 0xc1e68c8315a2152c6778ac71a4f359c56a4d1f805a02d419c4d1987260e545668a7f1595345e0438141032a08d433a8477072e2b145638ad115aa343e16e85a69a1304ec0a08d0782662ada674c3cd19d133fe0718ac306b6333a67cc06101c6032267bc197046617fa677c087046e334a667c4c115a5055e37f8156971306440ca8193156e2ae40a78b8882af036c02f8393011201845728ac3138e055c66981970332064c5638ad11572023456a8dbd18ad2b96567836315ca2b12300cccf037d055e1c982eb0bee0ca422580db00be02244e3860115a2066420785ff0c06055c05980b5096e2b52300c601032a064c55b8ab908b62e2a631c15918d118064e3805f01120e4c06d855f0c0217fc5678159072602241b18c69157a28dc5658c63081a2bd40408ac9016202d465accb5053528de6b2844b08c628da631c3930c062bd45648ddb067a0ec24e3c22d045e08c45608abf18c62b5237fc33d15920124567833b02b201fa0abc39507621bfc6ed83cd02ae116c55b419f8346067c4e34c238552308a674c139156d308e0e881cd184608aa670c331016a01f251dcc571475337e2608ac299b7065c55d4cd999322af212bc3550de5091605a824504ad10ee043843a998f2b046378ab8997f0654657c193138f271c55b4cab959e05660ac8ac48caf0fac6334465889608c416d801700d2093c2ae8395072e2b2c56a8ad100ce2aec0728c57158e195c55b81af08c90b6e000800b05b5119609c875501f611920a8c137158a054456749c79b3e2ae24d7c08108b70534562445588b611520c0c353044505a60c081689317262c4e382b3135526064c582b9056a26024c7c98f135d329e0698cde8fe31dfc3f84bbd87060dfc5664bb5977a2ed41198bb8977b08bc11b8bbc9947012c09049d180a60482469c7bb0f8e043c3d64841874e0ce2411c00f064d1f8628b88d30a311ed63da8841021a20823bfc77f0fc2208a4e1c9c313a206e40da87fe93a322fc0d9880893871f2c3e081b70f5926964e189a5056627422acc2ab023905ae07785570aa615642b9857f0b2e32fc693816a95cb038c38ac15901011bce024807c8dd3038c04046e3803600b418c46bf80a6343a357c10f14cd0ece1d985aa89bb32442758db6827f1374270846e817312ac6eb40b7827e2ce200bc017017202dc37986e90d5e1afc37182cb0e2a0ae457246af8d5e1b8e08286e90de61b8c13182710b7230fc2798714802f0a8c00b4c95857e19f23f2c17f03791cde290849f0e6d1f6e3ed87e5021e1eba649c10f0ff9323e02a8d5b0631294e52989089917329c21b4c85838a31e611881f096ff17cc2f5400781ae001a264c4a109912db6087880895b72f6c5b6827b17fd008e290841f004516d62928c4885f70bec1f4837a814316d468c4043808602824edc3b518f106064ed818115b5276e0c18ada936b2fec2278bce9317276c4da82bf13152b8e123820c8b9730e415985ca87671d5c1d94adb95c605f456d418183022dfa641c03500e131f6550814116d531ee077812c98ef03bc0b6437587420fac1ba4c7387420dd2636c195028206ea631c1d108be07e22dac5b504a931861758399065131760188070852709ac1494c47835e04da620c13d158917c61c182c30082156e2f8855a9877011c22081e8986310a42448442848707441218cc09857326402380b31971308e0718cf6982b011408f4c0d826e04d4058801900f529fe1cf82f506710bf617e83f307e211141798a7e9817092c0fe4bb7821a383246ec66518791c3e276870e85fb137c1f883f305fa29fa3cecde119aa17ea3c4c49f0952237232ec4fd0cba192a2b0c0590ac1160601980eb02fa034c0b6858100e11dce1bf80408dff0e6417583268da303ac0c9816c8d6b068c6aa45e381aa01ca145cbb70bc61bfc38883fb0515178e5db86b50f3a1dcc2f146b5976e1ce43c486d30d6a0aac3684bf589f619742964b6596ca0f345fa47738ee60ae43a84c078dfa31b437c4c03821e1aca367c2630d9d29b60318a6c97db035c0394bdf876a0f420ddc0d303762f0e6708070976f1c2c37f82c70dfa0fec3884bb180ce01945e983cd17b12ebe6e58072963710a403380651635198609e86609393147c4e4414980b60522011c4ed0045297602d8cc68bb3065c2ec4661832a2972003c34b006e01c2001c141000e0d146328661001e000c6c247a1810a1e8254bcc5b04ca2a5a5d5c04500f52e9e02983168d9f04243674ba1836e10425cfc04900fd1e5e26d84dd0205037e2c185730f2d028606f80a08b0316042a44a7187ea10524d7c9af13b915d62ba8a711c3628fa5ccc26517312e7610882d29393149429089c88e3b2f7c38e8bb694f3024453c4b99856a0a4a5c9c2b3129d2e465f58af7042e2f02324c03b0c91073e0e7820a9717069c5c4c0f902652d760148d6894f30bcc01745bd8b7a2ca4522814116292976074812c8b7b16f452e814316b916f609e813f14f109be2de826e970b13f46d74b83879a1e824d7c9cb056626ba59ac2b505a9263e59a898e93070ad44c14b7b806601c25bbc8a1116a0acc4644b7596aa347c4464b5f81fa13925adc1af02c52d5615c82bf11452d4600986f49483092c0fc45e389e2178a145c4f1051526de02e8a40931f26dc15f898e969b0ad463f8cfb0529)) (q (ReplayFast.packedGroup 6 0x1572051c0ff02a22adc01480a30aee2b1a051c0a3034e007c0128009065e33fc1a640a380560064670400b8032028c51485a9158e07b400545a981fe054455b80290aef09ec55f836f801a3302005c0a314520e4400f80250012002c1a6c0c9049a2b52005ccff00160abe1cb8ad083db04ec0f6807e8147054455b81d3055e028c1c8802b0b510abe034839101fe054455b854719760e5c56a8ad1059a2afc13d82af158e2b1468780e4855f069c22580ff02a22adc00f800904f60abc5638dcf1581069e01581a681ff03fc080c3a715a903fe0158331020231942a681ed145203fc55f836f15862b3c1a88357069a2b22166c2cd15a90dbe014823d0d0503fe0f68a29020231942a68577194a0cec10185e306de2b0c05180fe86df0cec101807386de01ca2f1c5e306df00140f7410182a22adc080823f832a2aea080c151156e039c09581ed03a628a207fc151156e016c101802b01fe08f411f823b157e2b1c56081a1010e0dbc0d68cd281ff054455b820301ce00ac00f80250012032467c80cb14522aec0a081950256297463280850002153455c807101fe040419d834f0cf62b4a341cdd315a90dbe2d18d4d06dd0d361a68ad28ceb160c2d181c904f607ba31fc14d197116a603a833b0661054600481508927124c55c4593959a112c53f449383262aea235c351159d114e10682a5040d0f9e146820c840708b40148cc104050b36015867485330d1437f8a28846b2b2c31f8ace84072afc11c8ac7045a00241668235158208e414c8ac6835300b40d3c84115a906461d380090482005c67c41578896113c56983630d05008612680e31a21002e6b0800b15a600742c98ac305ea2b340448393159e2aec06c8b89146e318c55e400b9ac20bd41788ac907162ef41a48cab0fd50026010800900162b2c062834b08d62b3a004c1ad00120e5c568815707ce28a20abc00907262b340058acb159e03b61ac8c5880130024010ca2900162b2c0768ace80132aec0d68021157e055c042800100122ae40d381a9156e2b1c0a084531af9055e55d81ad02ae008455f8191142a285c1018ad307ce157456882390462103c563849300ea15342cb81bf097631221e0c6070761080e0058acb15aa11745628acf06ae1a0a0d6c0db1575055e225800b1596055c51481ad03db0d6456741ad80162b2c062833682af112c0058acb032203140f681ad066633341788acd159202240ab41ed80422afc11c81ed158e124c2d48202835b112c567800b159606441a88ac9006e158404483c082af00dc2b0400b80422afc0058ab7035a2b1c11c8abb01b6055c5148345072a004456a80c5018634520abc00b156e055c3b9432b867a35ba0abc39500162adc0d38ab9010a06440108abf00ba2aec06d81ad158e08e466985f703ea2b3a005c39500422afc02e8191159e2aec06d800b079a2b440d881ab158e2ae46e6823904f602146698a5d0bee04ec0a08a2902ae07d619d836306be2b4c6a48ac882af02c4040400b9576036c1ca8021157e01740c880b1000628a40058ac703522ae4042815703ea1e8466985f706560cec4d741f580422afc062823515aa34bc560415780162b1c0d48ab9010a06c45688abb072a036c0018a29159e008455f80b1017a112c2278ad315aa055c1b18acd135e2e0c0f681f480172aec1ca80db000628a45678021157e02c411c800b089e2b4c1b18715158926be09d80808ee702c44d745a9995a01d2249c1ad1576050455b446b8c7e2b221f3c021157e06440d781b1156e2b1c2498aba878329fc56642fb81b22aea101c1ad03522aec3b98ab6804300842358a288043008406183c105f6008455d80d3034e2ae40d68ac70162030c03785470a9e16a42db8cc10486070c0e68ac1157a0f9c1018d2d15850bee061803519b1028623181f8804311ac55d8ab71452034c0a08ad51a46073455e803500de151c2b7802101420bea010c191035200846e6812c81db0314058835901da01f2235c0b10186330400d8cab1971096e12d8ac285f7331456941d382822aea050c0a115aa28a40698ac703220314061805919d62af401a8c0b1982090c037844b08d611b4560854b03a62b2c6778b25073a2b3417d8ad08ee71a1c55c40a181862b0c5148ac705a208cc0698c99157a028410782111582074410340a58486021c560402183a22b040e68abd004e00843b9846d014a28ec565477383a22b040e68abd005a009c010884115960f345688c571906039233ac46d1081194e56a822f1586029464145a7835a04e2233c24315810f0609d8cc1005204d21a3c39305ca0dc20fac3a30122093406481a9157234841e08ac0838f0bac194413185ca1dca006c24b15a9002e0d0805b04f6002c6698cdd0b4600340fa400b8012002c09840a588be2b4c05a80b1016602b40528a2919f2337a052c46d1596117c56980cb006a0d1c0398547014a0e5468b8aca814b2aec06580b5016200d42258087038e2b2c1a2865317da15342cb8675014a08dc5638ad508ce11ac5af8ab702820f3456885a708120b3c20681be96bf04e407d8b5e8ceb016433a8caf0bfd071e01a846315a60d3c5f6844b0a8e32ec0e38abf1a2f11b456a41c7838e08d40f84c839a32032c0718a291576345c55f80b319062b2c68f81f899072aec0718a290282065402c80cb068a) (q (ReplayFast.packedGroup 6 0x1642ff8c9f0a8e00dc03a808d1591028e0438085198d02361a282348013054455b800d0196055c5148ac703422aec0a0800908ee2afa004c15714520024012c035157a07341b7401181663302004c151156e2b1c0d081571452016400680cb0022002c0048159193d00460a88ab7158e029455f827b0dcd003600680111596019c0a88ab70342066c0d18ac715722b440468c5715a900360128011159606440068abf0462055c51482fb01462b2401b834b0ac20b6c04485928147028c560808f004a004456580670322003455f823102ae28a417d805900120bc407f8cd301122b341cf80c9048e2b5207fc011159603fc198801102022b2a051c02500222b2c0c8800d157e08c40ab8a2905f60164043843b19a6112c2a580a315920bc407f8aef15a903fe0ab8a290a96028c564801108d62b2a051c03706962fb2012cacf055e004456585131592055c51480a700222b2c0c8800d157e0e4c1a58acd004a29fa050ccbf1575004618e8191001a2afc118815714520bec00480a3068a0e5456a801108960284560808f048e03240318ab701fe1a5402c85ff19a615846ab85470b46001403a812903dd03fe0d08103158d02860068abf02ae28a40c88231072a0bec1a2801108962b5418e80a301422b1c12680ff02062adc6bb808d0925040e0d1810281ff003455f81c9010e0e540ab8a29068a064411882fb00b2002c00485ff19a6355c2a385a300ea07bc09d81291a0d02860068abf0392021c1ca815714520d140c8823105f60164005800919b617fc66985470b4601d40f7813b04f6341a006c00d0322093c0508cdf15a502860b380a11596064400481f901fe1cf2050c463014106465618ad51a720b7c562417384822a920accd091575055e0ab844b033e05640d38ac282af055c569819102e62b2c0ab8ad303522afc2278cdf034f05cc5658ad502ae2b4c00b8abb00c2002412081a704be032456682cf035a0e541a183a905d62b441948199081e17e42fb85970c0a06fc1d8813b1bb6012465c41a995aa055c569824b1482067c61184c104b5067e0ab8ad30323038c66f417395aa06445618159999e055e56a815715960d6c111801d195601fa0abcae51586271c0d68abb033e2adc0ca805b072a2b3c1b18159027631045cf8ac9067a1bdc66985f702e606040ab8abe82b32b3c1b1815919561f0a0accacf06c60cf45648159173d069e1d1824119f1067e005800908b604ca0c0c395067a351a0b9c39501022bd403f80b31592006c19e82e303f2112c19440a395962afc118805f035a0e44005800915aa0e8c1d48acd15a202241758299014503fe56a83a3159a0ea4568829905d6022402f81ad0722002c00481d1158208bc051c19f19a617dc6748326814306a40504073874a0ce40168a4115a9009617d846480430bc40c0400b8056002c5658025157200841c8839d073207d45684021957601cc56a80ff035a00840518abf00162b2c0a88ab700b6080c0738019032a000c6658cd3145204ec2fb81a680e706b456a802101462afc0a88ab70406039c1268247158e2b040d0827b1a6d00860d68151156e08fc0f68073158e0084568817301462afc0128ab902a22adc02d8203005210ec33f8ac1038a0a7c1308c6f157a377410782cf0b662b0a0b9c44b1a4d01ce0058acb02a22adc56780a3157e016c10180e704f605cc56a80ff19a629742a585a3027607cc227832315a60b6403981f7157907ce10180a303e62afa0fbcc69145107b60108ad1004a2ae40158089159a0e840f6417380422b440128ab90056031c0b9808903eb2b340f6c3eb06f505ce0518abf02a22adc02d820319a6168c56a824719422b02010c021157e028e014836e80432b540518ac3048203fc0108aba81ff009455c802b0052021c0448ac101fe2b32010c0a3158606b40a88ab70346002c56583cd0406039c6658cdd0282310413d8a2900422b1a051c151156e068c0058acb079a016c10180e700320bec0518a2915762b540b98ccb0ace04ec2fe81a7959e07d403f41738052021c5608ae3004a2ae40058acb02a22adc073828d053e2b1c13d86b50bae0b02051c2fb004a2ae4015802915aa028c043808915822b3412380ff874608340b9837a8147054455b82030346002c56583cd01ce074c665402581462b1c0128ac3034e002411240a3804a2b0c0518abf02a22adc13d80fe804b2b540518abf02a22adc0cd808500162b2c10180e7004a002412081ad03da33e45148abb02820e545628b8314ba2b4413d8d0f158d07b656a8151156e066c042800b1596016c101839107460ea42b38acd15a217f417583cd05320c9a081cd6715a103fe0d382fb005207b408180ff07ce2b020f6c00b072a2b2a0d3c2fb15aa028c55f8151156e066c0058acb0406039c01580c7049a091c5638ac104f60a3c33a810302de0e641f1837b1599028e051802903f5028e0518ad302cf117c56a40ff82a22adc042805b01fd040e0a88ab7010a016c14780ff8bb22aea051c1510016059c23d80a3049607da051c797027e11bc26f81028017054455b823f059a2afc0158151156e03fc13d8ac70406069c225800b014628a456281ed15860b740d6843b158231bc55c80850cfe15740e2833b157a091419841ed814628a400581a70896080c01582fb15aa0e9c198833b05b6) (ReplayFast.packedGroup 6 0x30638180bf8182112c05380bf00c612dc6f98b78817b098c51740af85662e7461c40a796a2029c05e86ef04a60ab436d40a78dfa015c05f80af04be0a141ed80d515b2029a06ac06700c62d9416340bd80ca018c030801f002a1c2c1ed812102b9029e06080bf096e2fda032c34700af1be405e80570e82019402b873880cb015c35b806300c230f41da86670c160f0c08286a280af1adc5a880bd0dde0f9c14581070222043c082833b00ca018c206816107ae1ae435884f5187a0ed433885e500ae0fd40d080d5014e2ec45b140a780e215342cb869300ce018c0d280a7073a06f45b48e0305a9035606980d50f550696038854d0a96165c0d282d5056306640de41a180ce018c0308a55079a2a7202bcc3d0ce21794332861509ea1a4c206806500c20f441e9805705aa0b4c0ca80d9037a16542c8854b0ae601c42d08a0f150a1e0438782ed1bcd015e349840d00ca018402b81a11c062a1435382b71736034c1ca8cb082c3103419d81610d721ac4031806109ea30f45b58aa10ce21794158819501a62f0c0de42b180ca018c03087ab05aa093c158849887cf02f4369879b1922184c2e186b30eb1056e031806102b615d453740bd817a2d42165c3d5051502f638886e50dde0f9c24680bf017a0b2c06084b7057230021f3c437017e02f416586ef002610ec03380650e9a1e1c3c182b916360f9c4da878488773854009874d0f0a11f41f3443798a60a2a1f3c06500c62b6a118c42304610ef620e847d086d0eee27a84f70ea10586030806302c1096e12d8271099e13543c94377891e145c26c8444865b294c43f432187120b5a17cc2f909060cb217cc32111ad08461088ae8839b125418c40dd984e0cf46164011839a011c06e801084870e0c01d833d05c606045bf830a83d30f9c0c0413f8ae217b418540dd896203742588047027d071e1de83bb005d037606e81cd029b011c0f48429187504fe0e68cbc81bb12c40e6843b06aa04fc1af81cd1982092c11680c7193633ac121844b06760ddc0a68c1f16f22fa46178c3517ee068402d8087038e037429c414d872a0e4c614413f86c2117c1af8355039a326c0a6845b048633ac66084b105c2092c09f82a108ce0be460082d117dd119e44688c916aa307a232c86b04a6231a22dc017039a011c03080f908b50dde179831106ed117e1af81cd1982092c61b445b861a07a221dc04703d105360a68c2a8843147c29289ca880b10140c9819b16ad101656f8b52816f02dc54c43e79b1a0262047c08f0a6101f61fc83f713cd0046008807c860f25244444095860e287404a43c592ea37821d9c93f1276129450641a3834611e21c8c49f10610e3627484c886f7139c25a436f8ade19821adc49f11090d363bf87f1108604244b443478a0e0a12197c943104a043c4bd432b9066043c4cf405580aa34aa052c0a50fda043c3ee43159726255217dc10901ca135453342f989822e8a16fc4eb09da255a16ec4eb09da21e216dc49f13e107d60fa8da084732ce45d2813d16cd08de11c823717950b660be8b34859b0afc29642c1857e192a122c19304890abe25584c283a3064c0e8429f86fe0d1a14cc3950655002e0aa800a851f033462e427b82fa1b42130c4eb09ad052619e814884b713ac1e2421b895e086a12ac4af097109364f189eb07f627a2123cc590719028e1f580a2848b033c3f2423f833631ea0abc4d909c2055a11ac5c904f908361fd820c846310742128a7a845f139c318422587f63252111c48d0e75084e15f826b17e908360db83b2840709ac6ff41ff89f60ad467e875718fd039627580e483ef042c39441f599ea2cd20acc12902b107ce2df85fa82832e6c5b18141150907c62758da283df13dc28541ed80760c242ad809680070e5400141d3832a06f20e8c1430b010726084810d106d06b618884488353014c3d88318834f024c109871c83470be4198419f805200b453983150631064656c86ec82eb1ed40ba810b021e1f7a0bac7ef0212259a037c1ff00dd059e025809e82b304240a28aa70d65055e17c833482a325f44c44103808e01fa080cd9b08890256183809481ff12a454140e58216368a065c10b021a207a052c0a5107a04244b140a58216043440e40a383561012050c2ab054605d2046cc7d175101ce0878df5078d01be24f8420804b170c2558526801b04ec08e8574801701146bd400981b635e2002c3871bd500060048abf02a22adc000800d000a33ac55e865308cd00160ab800480132b14006800104622b0c11c8ac705ba2c12000c15700020016072800c800300040538151156e0034065815714522aec56a8397000a05045688abf158a343c23b8ac6800b0e54565839715a22b5423680728003054455b81571452074c0a88ab7047e00240008abf000a00340658157145201640128c9e800b002c043808515822ae40e88de3055a0982000c151156e055c51481d302a22adc00680cb02ae28a402c8a15142e023456180a3059e00042a3854d0a9e165c2db8abb04aa065465384ab0bfe02143524001801a032c0ab8a2900de02840008004814700240a88ab7014608fc002c08d1586054455b800d019602d40ab8a2900b217fc6698c9f136e151c2d1800500ea07c419d832308960cdc565408d80122b1416e80a302a22adc0068abb032a032c05a81571452))))) (q (q (q (ReplayFast.packedGroup 6 0x16f41ac844902920cb610f81b5065905265dc8bc715d62d845e28bb504fe05222e3c13b0b7a14c22dfc13b02390d861b08b9e8b7b04dc09a80b11ae1168609d808100fe1bb40588019026614c65b8813d169108261538208839f0a9c0e744a1894e14c21e8c4a10f1d03fe1da80fe827f0ed427c83fb14c60b2c29486890d161a3c30586190c5e32441e88411007e1684192813e8b6f0fec1da8a630a521a24347860b0c5e2a2c64845b398b2325c1c445a989da28aa22ec45d1bbd169e50f88ca8b471abc465459387260dfc339439d8ade17cc1e6839d1046166a2c0c135026e0064058863e82c32194430885710b6058442c431980320c622bac4e90ae911065e9839d17b1055e0ab8c97088115de255849f10d115d627584ed12c915c608788ea84e712bc13944d18a3e13422b3cc9119022962268ca3109a20682241c4830f71158615a82ae8a1313a42538486855f194415743278a3e0c9a165c2cb14c5121e27f8486894333541de448787f61322139c51f04e5120e0f087ba887313a4668427383c213a432c827308710dee69482e083df03cc59b402d805a1d3a0c5c4830316121c28481ef094214841bd88908a13062c0f787fc890f062c25085210a11062e442889d09ee121c0c5455d89d234ca2adc51f0cb1153e2748c8a844b13ec11240a582f602920aec26304ca222a064c0c902b911ae25584a9125901be037892080fb100c6088c0915420d1403e42db85b602be15580ae88270d7420942db84ba0b6c23583470a9e142c27a89988a9f0d1c23587fd04ba0dec284c6990a150dee087837a88d7127c23542db84ba139c27b85090cd2153c16d89fb0cb1153e2a7825d09ee142433385bb18061cdc407454f910a127c12e84f70cda142a2a2ca8910c515063e887b90f9e01bc3df446f893e11ba070c3ad0f89013602680e08a7312ac54345318c6e1962296c01b013906160d981848a1f2d2c5b9813d17590b1616283368a0f0c8c60444e396b610fa270c4e1057e0ae44d844e192f20ad44c344df97c22f1410a8afc89af031c48b415182a2269211ac4fd0a5608d4345415182a20afc4be89b28993147c2a240dd81ba0d241a18c24848710d4121443989d210e203dc15500f502de05b8b66863300ac18c44c3919e0fec46c421d843a2a1225ccbdd089e303a126cc09068a2a8210ec34517a5071e10e8a6480fb071c126807d13d9000601980310001124e2498748896b224409488de8963122439d4493956a2a6a236c47d083a0252235c4a913290b665cc82d9191102be057846d113902be235888504ba13dc1318a43090e11ac442849309ee097446285090cce19c42dd85cd0bca0a9c0574499857e3782249c46b110a098c15684f704ba290c243c80f021e23a223fc565150911e624f863088ef0fac0d58cb683df148425081ee815f28b443480af116111be253891488db0974150c49f054111ae24f85211bb107263b781c90fd10a86290850e82b7114c1504027804e056a001c0d300050ef625383bc87cf10ac1f342f980b2327a0cec059175d05ae0ce816a829303440a4428589ee1b3a0d3c24f034d056e00d815a81b3036467b40098332002205dc5250175039626d80e484bb09741a382f908fe0a14236842f11250a1612e848311310976235848304ba11ac24185071b8e0a14509446b85f211fc235846d893e246c245878888d70cfc6ec40e1844e03820b2c16302ca169a233ca8d10bd117e087852114f9116e131842c82cb05940788162888b26044c5443b939a0acc4dd443796ea2dda1a3c51f0a4226b219fc51f068d0be617c833e885b043c51c440984c61aba17cc2f9085211ec5348487088607743c0888e85f3141c17c43f9821e10b21f3c30f08810b6e25482da87a710a46c582f108e105760ae83ee8787127c255893c87770c4469d8c6706c902fe01680be868f148449040bf8056007405f433f890e0cfa05fc01708f602fc08fc11f08810c9e29289c0861b040c5cf844885db043c0f842d396da238a165cdb50d110b1e1788a5e853b10240d583f2851706c404642898752090404642878a3e19da142c49f122909762908914840703cc08d41d794e219f20e3c24d07f20ff44f241a582522fd20d1c1d7041506862748b1882b306d40ac419f833e0e041bf8af8833f30141c18afa82c30acc0dc8b170405039626f84e30345023e1da80e48027004c047415d8026071a080c0130201056e009819e8243004c14e411f8026366a064c01314f102fe009830c814f004c62b408d80260322017c013005d008e46588d1094e233444788d510ea0ed4281802280cf015c28740638b8e37fa030c4a7052d015e29088d4803f09742a082ae802b148c30e401380ce015c00982810d3e023402b806700260a040318061003e005408f85bc811b019c1658b508027004c0468067051602fc34f401380260a2c03382cb017e029c35640c185c60c22033c0c100ce3862060c0670d3e2d6414480678516019c23d870b16a21b7c1dd86e50182098c0828a4280cf1c2c5a8806700c20da417f83bb0a1a199c3058c0681ab043c51940c187ae1d1a046c06300c2023205fc3d914d9029e09d801f002a047c0ad4065872a0c9a02bc0130dea0a2c032805707aa1c2a02bc057002602fc38180650e16123437a40578182029c02b8e15050d) (ReplayFast.packedGroup 6 0x2ecc01a80c117aa0e1c1798c7307d20bf418d40c185d631840ce844d04da098429d88dd11d5013619d8d1b0a8e15bc343824f032a3324113804d02f60c440a68dd1056e16d412e83b281332a1403c8cc280772a14011833b00f2028c0d58bd51986005c1aa803b00f708b404683a917b901d6029814b16c62e6c0aa8a8500060f345ec8395063a036c011833b00f20d545118a2517a20da401b800705c6361c23d85470a9215bc2aa809915da01d45c3818901460e240b3407580060f2c1e78059010a03bc343853304da10942f4405386aa1174029811c80d30d541be838302ce2bb2029c07900a62f440348b9b00460cec0bd862115da06245c38085032604f2029cb9b00a601d435f8b6280eb008c1a88bd306be2a1406d833b00f2000c1e68bd900ea100c1f1819502f6161463b81ef170d014e011835117a60d7c54280531736036c19d83550236080c07380f701e22e1c2028b6300060f345ec840307c601ec2c2816d02fe2bb46c7838707e501ee542807900eb153403a402397362f5c03d811d02962d8c0ca868106aa06ec542802317a200dc02c810500f2288c5128449000e23342a385490ade17b418b804b02ce328c36c837d01ce2e1c09580850a0604645ea8c5917a60b8c06083cb0616129c0f841198bce0b9414f829b06160c24297841f076e046413686c2862f01e45e880070a9215545128aed01322f4c12fca5f17b901ee1aa8bd703762a140118bd100f205ec03d862115d906ee0aa8baa80f711240bd8355009606245c38085032601ec09ec0db00f20d545428059006e001c0dd85470a9a0b3c2cb81bd075617fc116825104be2f32011cbd707be2e6c0a58b63065a2a1409e8bd3043a000c1e68bd900460f7418b848903962f7218bcbdb09822f346868bdc827b014c643831713a2325c2148b1f0a0a170207ac0f701ea0bc409e431780a60bc418b8719055a0f4c5ae8053190e11842148d4b17b911860298c8705e22c7c221846106690f4e02982f1005e2f5c0298c87004e015464b83dd0a0a0f4a013c02700422f7222ecc551509114e62c8bd488930d5419e834b17a6002c542407980f22e6a0a0cb8b16c504f622b833480f304ec1aa8141150a01e45b1813d18aa2cca0f6c3551971050e1c181ec80f304ec5c58141150a04ec1aa807902862f5a220c355028735c457a8bd1170e2ccc0be8d1317b2050c19d83590882036c20783751a8a2bb20a1c355010101e60a08a8506aa01e20a0c06902862ccc6a1814088630cb45eb43758706292c32443559b7a2f72196c35f02aa1bb2186c0fb02710b661c98bd48487090c18542c3970e0dd45ea4099851e15242f685470be600c41c1809905320b0c06084ab09b909fe2608bcc84fb11745ee42718abe064c0ca825b970e186c5b1424b829e2d8a121c433004508e66cf8b628457140410fc2b914c1085e28283e083ff200c43c81090f8d07a6275825a83cb147c5284191921223cc5318191055223020c8c8f312120644156880a83231a3c31783fb174105860698cb082a7217c51787b8829b034c6818d1a82930f8c201413389560bb2090c4fd04fa2cc4325411f84c60ae42f040f383722c72063c429091214142388c99018e092c198878c81c716ec305827109aa293a000c345000102b627d889280ef17942e185d505b1018e28f834d143100060008070808f0fec0ff404581b60ec40df84a904a2312201dc05f01120e64669401180760044685403b8276351457b8bfd15ea2fe401d8383008a08e459c82c30aae17dc2f78c0d06760d8c1ac8bff17f60b8c05040458dda01141b18cb917fe038c031401180222ff400880770276351402380e317222bdc5e08af517f202641c185570bde02b4376836306b22ffc5fd82e3008102b6008813b0b7a08e203bc0110276351457b80471782020465c8049008a2fe459c8bfd16420d645ff8bfb05c617c2023c011027631ac023806389822faa023c01117fa04ec6348bfe802304ec03b8063008e00440818cb9016602d4056848d0a0a0d5470940ad8276040c24685050a2e04ec081848d002214141ac847508620532031c13b023e16f407985cd015a2bd4090843500ee11ec53a88811132098c47288f3176e018a090cb6f027a2d1a079c13b023e16f403b80ad08f62bd400b8505089635140c886ed008a054c6b983590166079423a84730862048407984b308a608ac0a481330ab205820f2c13b0a0a2b8407b8c14826709fc26f8be304862bc208fc0ad08f601dc065c5050a2d02b603b80ad091a14542d040ad80ee112c09d8d4516022f240568bf3042e30740658c1b06b2051a065cd4516022bd40f48c18815b04ec6a28b0100ee35cc071850f1696020465c818315b200646898c211716103c0c780cb107d02860c0847d061501de03b813b05560a0a03bc0a1015a14541ea813b010202c403f801902661bb414182a900ed02b609d80ad023a14c2056c13b0b0102862df85c719e60aa42df8cf303ca02b4023813b0b7a173428a804908920cb203bc0470092007400d813b1a8a02cc05880b501c601dc19982a301420c341028add043e0522056c13b1a8a32e405680b1026614c415480a10a2a2bd456e85d7023e079a2ebc101043e1736597813d16c1079609d8d450052006465c807f0166038c15482a303ca08142e3851515ea)) (q (ReplayFast.packedGroup 6 0xdc5cd8bd700062ccc011803b17a6101c62c878b07c60d645c381d1150900ee01d8a8500860ab416b403b872a003c5e882e300be008c01b83f51736036c0018b33007e0db403c8a23144a001c6c385470be615fc14c84ff007610340518b87010a03ac0c9817d0ad605b46a0852f07ca0ee413284250c3d00ee03c800f17a2001c2a68597072a017c01b8b9b01b602440018b3306aa00ec046822d00962e1c1f58378809702140c9817d02c100de5cd80db001e2f440018b3300f22f641cb8199081e01240de817b02fa0b5c5c38a850696001c2a3803700962f4a01bc00f006e2f42024c00f17a22f5c03c85950a96001c542804901da2f4a024c591004601e40078bd10b2a152c0038a850bee2f645cd8bd700060a640228041073a00e62208b628047003c5e8833b067a31645e9400f80062ccc0118aed001e0002018c3a317b9008e1aa83871bd6013c156809e801f060c5cd400180062ccc00080e916c603ac005400197ae03440018b33007201e40248a8500022f5454f8dd480030124542800f01a2000c5998039012601e40288bd3043a00042a385490afe32a408a8b9b00f2000c599803900620e1400782ff009a008c5ec840d0146293413d8b868093003c17f8003166601e4512804906be2bd45cd814f16c6014c5e9839500aa2f541798069032a1c0413c406981220344206840f17b20e840518b87075a016c0018b33007201e41aa80970b3e05ac116828b179d01561ca805b01a200e4041838105d6025c31c85570aa615b42b985350bce044c330826706e20f2c1e7842704c1014e0078b9b15ea053c5b1819500062ccc03c851317b201442078bd5070209e2007cbd1001e0cec19e834917a609f45ed400f97a219242a985e70aae15b403c8621150a0e0c0018b330072024c5128bd7001e0efc029811300aa2f4c1ac800918b223345ea838b0536277c41d83f7031e00d45ec40558c92155c2f785f70aa60e0c041805f05c60a640c0830b0a5e13fc0ef847d094e099c21c405380062ccc07480eb04b5003e32485570ada034401c8143001e0452028c35118b101360018b330306103c011404b873a08e2022c3cd028201061e6824b17ad00261aa800904ae0024178825f150a035c0018b33006601e419d835306a201c45ed854d0b2e010400b835509822f340b98bdc8083103420c803b80062ccc03c81af03562d8c5cd8b8702fa074a004c0091a3a2f7201bc079000e009c2a88bd50c0e19cc1be8a1080132f5c5e8840d00062ccc03c8355144a2e6c06d8037150a016400380270a8e15345ea856f0b2e02441cf8c59011a0f541eb8357045a2f6c09b8b630cc2074c0be8b870cae2f6400484bb085e1aea01bc00306b2316401b8b630c36053c220403797a22f541bf83930112036c2068003166601e41aa805b032a09e4576808b064205ec658822d011a0e9c5ee4027800e34942c9400b9b3e2e1a001cbd7008a000c020800b17a20bc41238ba6801701040228355004e2a1401b839308a5000e00183550016059c022804b071200ec62c404b809a002c025804505e20d444e88c9701ea0732026c355001608a452b404586aa000c0138a85081a2f4c020821d072a035c022837d076202643024045806e2f4406b800b0006103403c83551b1e2e9c57682f3051e2f542a8838107810106001800b00770f5c08e40378016000c206807900d2001c6928672804f055462a400b8006103403c817b00162bb4025818917362e1c0c9802717a2036c0de85950a96001c5428bd702aa07b2013c00b15da2e6c0c48b87032605ec001840d00f2036c0de85950a96009c2188a85043a346a013c355004e095c542402780162bb45cd8189170e064c001840d00f205ec06d81bd0b2a152c0138d1a805f0df41c382d90761009e178800b15da012c045833b069e2f6c02a80f5004e00ba005c00302f610340058bd1006e2a145cd803b0047033403c828f004615345ec8597056100ee20d84170a26087201bc00b08622f42005c03702f6000c206835517ae00ec00581bb17a60cec1ca8374807705ec03c8621150900de0678b9a80630a3c0668d008007000c5eb402381b601e4018828f0a9215342aa8597012e3754122837d0585005606d807919861812001c023067601e4029815502962e6c5428b6300062f4c1a8835717a22f6c00385470bce00dc5ec8035170e005413f403780f2001c2a886070a9a165c06d840f072e074c339817b00d100d61d280a3035632d45ea401580f2001c2a485ed0a8e15bc00b803717a6065402c80db06aa288c512808501de08fc3438503002a00242ff8bd907262f745ea80a708d20bd45e78277006a14cc0e1802f00a2045c5d98069008100d617382e919c9005603c80070a8e15bc34385510c0e15342cb8037032a0d545118a25045a02a400a8bcf008a103c5ec83a5051500561aa82b7046e31b40bd817f15da088452b400380a62e6c0a58b63032a0554542805901b6008c19d8a23072a000c1e683cb17b2005c01d8b87010a02642ab858319a601345e6803515da00c40bf8097070a31dc6ea8014809b0d541198bdd014e2f3a01ac05302aa2a1402c8b9b02962d8c0ca80db0046000c1e68bd900ea0d7401d8b87010a0e5419d809919a6160c0778bdb05fe0f2c1e783db00f2288c5128d1b0a8e17cc2b78687009a) (q (ReplayFast.packedGroup 6 0xbb43d682a7055601ea046c2ad023a234c5a78515167901ee3e085610f7d011603a8aaf00f601d455783e7008901ee3e480470f9e055c1918481039630ca03cc0750a3e1f2425487c709d603fc023863115b20f5434487cf14e21e3a03ac7d100ea01ec15680790f961f1c2758521054e197c32285410916022e1d7804680f71eb404587d10a4201ea045c49f0fa101ee3e387bd08121eea03cc4ab055a1ee203ac0e10f9501c644681b70ff901a6406889b08b6239a004c4ff0011019e0a785bc805b02fc01640578956086202ac1a509aa2ab2023c055119e233443a8067114a13b402b88d9098613ec15588b7056a011c25f867c80ab21d402a87c300ce22944668a9711950156573805480cf0a9c02b40658c621a24279405791b2015c45b8801111e21d44658c030b72017e61f84f280af21d444782631002015c154885d0956168a02ac8d710ea015415685a71001015646b885d04ba12ac03388d680a713b432c81e918ea0bfc53b827480a32ac43f0404f8a020ae4157404d84a62322025cb0d173e0e3a024ca2f099e19e2022c0c70929010e08788e280830d0c593403f8392206201dc15d14cd00e624480ca806f0cbc13a4035821e07a2019c42b088d00be25c8c16804f21bc42b81e11131008e18389188043120c3e6401589d613b44a3401385463272007c4fb07f613ac264400b821604244a34009864a108c2284007893e1952001c353192d00065cd801315da001c000805908fd0006000840f01b6003c5ea839b033202240018b3300f200246698cb10ae605ec0be8b8700162d8c0118bdc80170d540098aed002a2f44027809d054a3602004c01517a2001c0108b63004e00241638bdc8013001c0098aed17a6002c10e80091619002e0078bd505d6152c2fb80db00062ccc03c806500162dec542402780262bb400a8bd1009e022c000840f01b606641fa800f00062ccc03c83550b2a06f40df817b02fa094404e8b87179a088411380f902ee03240ed83ee804308b4000840f01b6066403c835500422f345ee80230ae61654300402380062ccc074801517a2001c0008079004500860108bdc8047166c1638bd28043000c59980e9002a2f44000840f01b6066403c84c104a22f6c0df80210b2a2f4c2b9859a802b001c0098aed0002103c0078bd500f2009c23f40078002103c0078bd500f200545e9800717a2009c542835917ad005619d801517a2001e0038bd6802b003c5ea82eb0002103c06d839b00f20dfc01383b1150a181400585f700c9001e19d801315da000420780db033201e41aa835f0132165430280070379002e0008003008a0f34020803917ad00260a78bd6800f05ec0178d8e80032f5c5ec80090002001c009821d0aca2bb2003c07900062ccc5ec8007150a00cc06980710a8e15fc2b7800f17aa00245e9839900be02240098aed00162d8c0748195025617fc00a81ab03622e1c5e782bd1a81002e5ec801315da00245e9807900062ccc0038a850066034c0388547035e00540c9800a802b022c0078bd50732017c044835500f617fa003c00700020d543794013800600545994007801e2f540048bd307320bac0008bd100261524011832900be022403c800701b62a14138844b045a37045ee40238002003c5ea800917a60bac2fa801380062ccc01f800f17aa17b41bf82428003004c011800080633194330402380062ccc0098bd1007e0cec0078bd500122f4c175839900f2103406d837f004e0ec4542860506c617dc2f780a117b5004e19d800f17aa00245e982eb0732017c0448003166601e41aa835f06ba2a145ed80db006601c400b80990a8e160c2f9856f065212e40538bcf032e03646778bcb002606ac0d78b8716c603ac0be8d4118da172c095400197a2003c5ea800900f200041b18a85000e151c2f38149053500065e88bd317b600045c381ab002e0d542608bcd05122f72000c017001e2f5406d8003166600fc175839900be02241aa80eb02fa000457684c100462f345ee8bb30482029c0988bcf0bd619ac2978bcb03860884103402386aa13045e68bdd048233c2004c00f17aa02240018b3300f2144c5e8803f05ca036c1c9837f00120cec1ac8357150a2f6c013800706d610342a384350afe179c5d9803509822e1c5e681c701d6064c6a082f9033a08045e5400980120e9419882f7001e0a74201400f80062ccc5cd800f15da00560c18000801f00c45cd803717b2103c1cb800f17a6036c1be8bd7004631641d88359002a2a1201bc00f17a62e6c5eb80031666316432b833b06b22e1c54281d107c6319a007cb9b00620df40018b33001e2f4403c8a23144a010c5c3808501d6064c0be8049009600ec01b809106aa08b404681b1179e08dc1198bcd044214b4103404b80062ccc5cd8043170e05f40c980eb010a00ec01b803106fa003c5e8809100f20d545118a2501360a9c024822d011a06c45e78237188a2f72024c33d072a0b8c02f80db007e17fc6698cb30ad217ac2fb8113061606040ef84a0808700dc01d81ab07d6102a01dc031001e2f4419e83951736036c1be8003166601e45ec80490332103c0de83b102fa181400a8b870bee2a140228298806f00c40078bd1067a0e545cd80db06fa000c599807907420dcc5ec80490332103c0de83b102f605f43018b87073a05dc5b140318062) (ReplayFast.packedGroup 6 0x2561568094815312b43db8178812b01f455780950dc1029e0448083010e1cb43bc87a900ae36ac6d94095814e020c04382a7012a048c1fa80c101921d843af80a90a0a00e428b876708f60c1410d40c982460fd404180870a7e173c2e886190b5e095406487750ef21db43b8860f00721c12064c083010e028a060c085010e1c84393871f0e36140c5a6872e817f1c6c27e8b4c81530a9c3af8765010a020c38282c506462c1c0c68b94814f0f6404ac2a70df6025439a87170e6614942758083010e015c2558c42812b02240418087014e043404a871f0eba015c2d686271b661da2053c083010e1aac35086a9014714fc050c5d1013716bc02b409782161eea04acda90a7d01f6151807d0ed6147c04a87610e660214041869b05561b2204ac4ab05521c7a03ec09505561b840428083010e14fc2e9858d1b2e0a5c255807c812b022404386e10a7e17443228db30f2101f615486c08087299c13288b280270aac00982810042010c04a807d0ffa1fec404880314d6204a03ec0950086004c1408021055601d408e8097013201f444b409982b202f44714097804201f443f409580260a0401082ab0086025404b886f0ff629c4311409780260a0402182ab012a008404b8a970546222a04bc0bd004102560108075023a12d458a8c470829016e27f85031135012e094802680870aac0098281023a201443d802111be010c04a88f08087004c140811d100a012c43d802111be043455780428097004c43d82810042237c44988db009623cc02d88f6812b043403ec1b51651016e08682630a42128c02d88cd091e145c26c805280b704341818a388097004c46d887b0502008446f810d11ee107c02588f50a0a145c23d809480970434236404380260a04023804b054629140ae834b0859002e3ed800b104e043440b4013802621bc00988890a3a01f4247801300b6146c277887b05462204021887080fb01f4009887a80fb01f4023805b00260ebc43f841907ea1e3c34586190c1e21e203ec0131111010e28f841d09d209ac24c86890cb60ed443c401380b6010c04b82ff0136026405083f500fa025c28e8013091e23cc1fd84131211004e28e8c4f012e325c0098361049a011a050c05b00fa1e3c34485bb0136010c359409b8a3a026c247889900b601f428e8893012e147c17f847b0a3613bc20e84a7077a0f4431986250cc60f242a782a302b9026e20d8c4f012e325c02d809b0a0e223a04dc8cd075e268a009c0970a3a026c6bf80131895026e0b2843f05520dea04cc3bd0e4618f203ec09705fe016c021851d00fa123c47d8919077a18ec3088c9111d901f6450809700b6010c6278c97083601f404c809b0a0e280204dc043114201f41d78099919a00840948b6b19da2cfa03ec41b189e025c64b851b09b6026427181631b3e0fc403e40998a3a025c6bf8c4f0132304a04bc51d0136123c04b409b8136226404d805b00860aa401381f281371474627809b012e124204fc1911231026e28e848f01361034021809f094e0cfc53e409f9232147c0c885b114f9026e021851d0136123c20d89111212147c2538a7c8137147404b8c5081330b846a982a319c5025e28d84d9012e026462684468133025c28d84d9088e158c009c01305c1025e3b1804680b7313c20d890b075e147462780430836016c24780971326233404c82bf054626e204ccdc313c1025e50483af13dd016e02d8043189e147404c820f03ce026c4d58a0b0046098c2578096813711ec13989128133106c02d84ed189e242c48e88f51136244c04c84a7044902666278867054a22ba04bca2114cd016e02d8c4f12cd016e627896d0086313c4a6897300b621fc6e182bf0546254a02dcc4f0a36136c021897305562b9c410894d0f7604740948623162a0fd41fe8d9f07e225ba021c05b189e220c04b805b189e0aac04c8ae700850266627805b05560264429810f13f1010e02188508133041404b809b013e0ed404c409f989e016c473409789da026c02d8097189e05d420d82a7055a0f0c04f87f70fea08943f3409f821a04a44fc88e3042626fa04dc05b189e27d4627805b12da043c155884480b7016c46f805b11da025c02d8105013605ec43c826303fe0a8c45382bf02be2b9c0928bf511c5026e155880300b7026c087805b0556204a04dc88900b7106c02d887b021e016c155880481330fec04c405b876a041402d887f0b6e0fec3dd80998a5204940af405b812e147428d84ef021e041c08882ab04c620241da851f09d60fec54083af059614a434483ad00b6196c20e82310daa123c3654097813221bc04d82ab1122043c414809f012e20b204fc2ab10de2244087810d15ce1eba04dc86f189e267408782ab105d02664a782ab0655025e1d783ad0a1204fa038c071112d024e249804681231414559408d87aa123c141851c80f713dc6c840798a4211e203ac1ff021604343fd40458a3e0192010c0750f821eec02287cd09d21f5428f8021054a1efc15687ad00ee1b32010c7d50a3e1eec02287cd09d21ee401084af017619643df8c75054e234c13a407580ea0aa43dc40758f7601143e681e10f7a28b42e184af09d2149c29087d0808b1f2402287d309ea1cdc3e840458faa01e43e28075155e011c3e484fb0a3e1f1c1da804508f612243e785b306461eec04687b90956)))) (q (q (ReplayFast.packedGroup 6 0x1aa043c4ab0ab501ae12e82a101822212008c011174900e601c82ab117a21f444a806b120e01ee253804480d7225448388ff0572147c276806b007202e449c81dd18620ab416789350a8a08aa036c481008d01ae03584ab120a241c273855b00f62252035c863055a00e2020c4f9050d00e644a806b120e21f4022806d0072129c25589328073036c020806d010e0f6405180390a8a12ac495892f126a08ac4834087813612ac49b406d854a028c45e80d100da129c47f406d81b601041ec803910fa2404454880700ee241a020c0410041016618280468083016416d806d008201640238087109234ec245836d10960c4c426408790fa01ac02c890714921e8c4cd406d83160162035c0a311790166020804701b6028c02c83d500d6021c0468959011e274c24783bb08d601b2047c087014602344ac810900d624bc020804701b6016456c89d503c207ca046c08f120e021c035851f0119023e04381b30082011c06d805915b2241c3d182b901c102364d0892b0956023c4cd408780d6016440a8041120e011c06d8ad9109613e4051883904a6087c415406b8082011c06d805915b2241c09d80a3011a01ac42488391096129c27484f9054a20d415a828680d7028c06d8041008e2b64483806b12b225bc0d983c50572252a035c0a301b604ec0208047011a241c206806b012a274c03b82a5138901b6483851f01b101ae2538109120e147c53e889480b3241c051884f13ae25c43d189a880830164020813b01460294035895912e2258c0d98aa903ee143448386670cde07d438485890a8606140a2819b01de037c0b7406b8082241402c8285019d0166020881d109e035c369883c8083201c09d811d10fa042402088e114360bec24f89028083028c0208807036622f2020c8ef10fa010402c806b00da035c09d80db081a028c45e8807014223841468c5b145e021c24b83b50c12184c269826704d215e42ef86170b1e05140c2812702de160c2c385850152176c18f830105de2f7c1cd840101560aec16a40418276047443e80d71646145451e833b028e010459540e1878a25ba06dc8fd112a201c05180db12b222e40878a35139d036e403889510fa06dc06d85bb180613b403c89f681b7177c16a82b9120d036605188b9021e032206bc109021a20f2050c02111de21f405088e08147028c068c905013721f4483825d09e2147c285849f0135033e4158a1f1335028e067801301460f6448380d10a3e26844f987f31546127c4ff40cf8026028c1ec890701a2035c41e899b0fda098c36385b90b8a033c15189bc81af028c48383b500260f64068851f05520a8c05087b302661f62068c51f103a1eec4b1896b011e12ac15489248147028c068808a814721fc42389a711c6028c4fe40d180260f540448907100e008447788fd01a22382069c34f008d03460858566819f13ec15f860c819b01e44424077962601dc348404589da011205fc59d017d021638e808504222bca065c4890a0a1f82064ca6709aa07c2060c80f143e23a2002c005025d02ae00280aa817f001429b40a9800a14d2026c04d10d9029e124823d05c1028e1fc8c02814302f454b897e8137213450f89f6812b281456c8a0281130f6c0094087821a038a042c71d034e08545dd4083867a011a03ec89f110e247c408845f11d501862b88886800b001403084f709ea1d4a030c0050a1a199c3838521093e08bc002c00500fa1bc2002c0610dba020c04380050136162a002c005010a020c37d8d970dc101860448061054a1daa002c0050d790226002852501121b14276853f0baa149c002849f0dad0226030808501061e5404485d30b1a365c3a140898196018615280610112021c6d9864d0baa025403e80c8812b02240438db30c8a1a3432685d5010a36c4279874480c301f41528005010a020c04386d70ed21dec6d885d30b1a061c44240058e1a01f404a800480af043408f4005854e001415680890106021c0ea805700c21c7c3b5874505722f9457f825317e208ec6824061855a015c0428083010e029c397875b056602841494057810a1d743be87770e96193c2ea8691059a1dd2002c085000a0fd403080570eba1d2c3278cfb0581015e156800507ea018405180570dd5028e0428087017e1c7a030c2ad00c100161568061010e001405180a70eba07543a282b917cd029e15680a3010e030404280a709f62d3406740a78eea0ab405180c100af0ad402b40a3855a029c05180a90e560fec39340a9855a029c05180a911560fec3b240a9855a029c0518085010e0a542e886450b5e175428f80a90199015e0428087052a17442d7808300ad0336041808700ae1dea054c089010e129424e84c50a4d028e0428083010e1df439780a30ed5029e15680cc8147028414a40618106021c3be872f0ed6028c3a1400581a20ab40418c450592082405480c302e20fb40d18505027229fc0028b0b16062c2456b83cd02a1001615682090416076405981cf0112021c0028447014e1a7403040d1855a034c62282ad01a602145cb81eb010a2e3c066c0d1019a0fec38940d3810a021c5c682ad01a20214043840f16f903460428089010e1ddc3d388ab0e561e946d884a51702126a067c73509560a5a030c085010e1ea43b48061110903363ba879f056a1d92065c53f0e8503263ae853f0e69) (ReplayFast.packedGroup 6 0x6c1538477040a067c042807d00221f5a024c0c1153100ce024807b01c6008407282a7024a2a6405b80d302122ffc0198bf8819703c4030407b952a038403d404b80960c54065409b824a300201dc4eb09da00ea03ec09b0236265a000c00100f900fe000803e8137000404d40918002119a021c091008501c6000807080a301440214125800210da091c00105bd047e00084d682370004270411380020722088cae7008504361bb8042821700045ba410780021112082c00113850406618804281ff000458240ef95b2010a075cdb90085039e1ed804281cb0f5402140e387b2010a070c5050085037e000888c81b700044c640d98002230206bc0011171034600087fe819f00040ea40cb8002256a064c00113b1031e00088c4817b122402140b5891a010a053c0010fc502660008944812b000412c408f800222fa044c0011185021e247804281071464021407b8a36010a03bc00110b501ce000899080df00044bb406b8002228a034c0010505004e009880280c7004c4134061800222ea02dc86f0572013600088728097000458789508093000415381d48077004c40d4033966e06a40218511087a2c7a011c8ed11f62224011810f146a2282011c8fb102622241da80331232129c0248021067e010c48c84a7146201641ed82ad0002079c011804d04b22efa019c043076a204c44484ed055a21b425580331462197c17f86450f322474153806f116900ce15389c8802f2abc021401391be004c47680011172238c1068890802723b443c88910026010c00088b911ca032c473822b00ee119c15288a68027000445c807b1121000615580010026005c01988911006026446f401780c2004c01982a905460c9c00b803a805b008444b80bd11e1004e0198013005a0434000402d899e13346fc80328003010c00082810041004e0218001050200cc009810d0041004e00982a9002f12ac0218001050200cc06b826310ad004e064803280030aac02d80750086018c02d82ab023a01cc019802100d2023c04180010026005c1548b4300d6113c59e8b4510820e9c015802d026a2cb4080804b162101ae406890b02b2226a009c04300b601a4047802100c60aac08e807300260d8c1ab8b3d00d62d1425b80c5026e0032034c06300b60aac08e8073006600740238a3f00062cf4083810500d101ae061806b026e2d041e68b10810701cc04340038006042459d406380c6237a00ecb9f010201fc59d80b5003a020c1998b3c80c70aac02d807500c600cc15488610956032202dc0430112047c02d808d811623c202dc0430112022c021805b023e00cc046809480b7010c08f88970086224c0448073055600cc44888a111361ff402d83fb020a276c39f4095946a238a039c0430446022c0218095094e023415189c9018e010c15580330546088c04680950e7611ec067805900e6029a067c08d012a0aa402182ab023a12c401981e715562cb2039c03300b201cc07f88b4818f047c47884dd11c5029e1b382a90ff1025602184b10066239404a8909023e23cc0108a97054622b204ac04300660aac258880b11ca043c48c851f081a027c47985b109b9023603082ab05a600ca043c0a703f900ce0218033011a257443d808701121eec047887f0b6e2582046c043010e023c08940878086021c08f887f00662a42043c0430066004c1ef806110ee21e404a857b0552021a019c2ab011a010c06880cf055222046188033018d0346154887909d62224441887b10aa12ac28f83b5090e07c4030887e810f13ac444808710a9033e067808d90f2010c04487bb011e21fc43d87fb10de06d404640cf81ee033c02c8878819f21e407f8888815f28fc0858b3c81571cec0214039818a00e2054c4b1008500e601c8d1d01c902960fe81fb018614f2051c043198212c4371407d9016230448488991232291c440406b81863232021c0af022201ac153804301c201f40308111014a038c00780ce808703bc088804280fb028c03e80e6814702bc0528111021e032408784cd099e37e203ec0ab022202bc06882ad015201f407580a309da011406c80da814713b406f82910145044624f80a281db041c59d40c197f204445fd40ab8156030425580a9054a03b405284eb03ca0382019c6850065030615280c082030ce46a7802b003a040206cc0ef01b203ac05c4095812a0f1a023c0471685041e51f81111679011e0838b3b192e011c59e40618556046c08f806101cd047e1ec801282370aac03a405587f60ae402a4119913611f444c411780da226a08ac3e1042e1462089c3ad10fd011e1a1804682230d04023410b868a011a084c34b008d041e1a48046820b0c8c023403987e200e207fc4a709a1018e08e806281f3043c31640f7890a011a07ac8911142003c44b40f18572224a06ec36501ba011a06bc15310c101f6132826301ad01ae035807c80c301ac030404380d6010a077c06b084103b6035846481d701ac4c740e780d62042071c06b121d0386035892281bf01ac49840db80d6250206cc06b13b9035e035898481a301ac45940cf80d623e2060c06b10d502be0358886815701ac46340a980d6227a052c06b11d5028e035891e80670c3c0194037945a339c01b40a1945a339c493409b89c210ea04ac303008d023e1ea8012811b042c2be873080eb01d4469406b815e)) (q (ReplayFast.packedGroup 6 0x241b7400d894e0ae41318e110c96048432e86890d1601740e281950b76190c359803d01d2078c05f85990ade32ec096800918f1002e0058023001a24e40058023001a0ae428f800108f621e400a88810f3a004200ac2dd0016008c00682b9000202f44418de1019a1a22006c04d01ae008c28f800b04c6003400a86ae801b008c28f800b0026003200ac49f018d002e011800b000211ec00a809105ba001c47440158046002c00084eb0a3e11ec06f853910ad002e1a3800a80270ab4068400f801e226a005c00b10dd004662f8883001f02d402c400b855a002c24f889c801b13b403b80251459000600682a50001002e00984ed0a4e003c2d44001801a002c27680230002077428f8577054e149c2d48013001f170c5168010801b003c156800c801f049400580230002077428f800f095602842dc8c3f125214aa007c4ed0a4e02ec2e18a2d014202e4037400d8046042c00081dd001600dc011851f001a13b42e18527093e16e461f852b099613f406d807104dd0036088800280170b7401186970016003c44240018046147c006801509d2129c000886f09fa19da000c00d002a000401184e901ee11f425380170a3e15740228689015a14aa00bc0df011213f4077808f003219f200ac015002e008c006800105ba007427e8a5b097a0a1a00ec2dd0046003400dc89d1136127c0204017802a12542ba80230a3e22642378064802b048c011800d01be031c27e800f893e0a1a006c0230a3e002c00680d70216037c0638263093e1abc15380d0801b0004011800305720034219811901c2014425380f51125003601182b90002002c28f80030216005400d889d093e003408b8429054e0044029400d8036042c15c80e7021a0bfc01a82a70ff9002e02d80228003002c001800100a21364070802310f221bc026888315261a24221863511020ef400b80588017008c28f800d001e042c0658015094e006c1da82a705da002a00dc0d70572224200ac0d905722262007c0030002038c00782a50039003e0018001001a13b402884ef01c6008c2d881d6801b000400180e301d5000600082ad0046003427e8001001e0a9c1ad80cf0096289c143400f8aee13b40068001004601141538077018e1c94035400d80020ab415380df019e025400a8023001a001c4c18bf28003003c01188971012238c43f810f0a3e300c53e85b9094e127c61f8001020203245498a06801f004c0108023003600a4011802b10520e44007402b8046011424f880e8053008c01080d10037043c00d8061146a037a00dc10f0036291c44940218076008c001888500f2022c1d686410d12039c5318021110206b44af4021883e0e3417f80dd063a010c33188f4803b033c60e40078a3e001a00cc3fb00c100361298856800701a4001400b8ffa0ae40684003801a000c03d801901ce038c0a5800b005a02bc045887f11c600745b6400b81c2020c03d801901c6039c00180290272191c01080a90aea367c00580390046148c045808f00ca225a014c00d00f6006407380a9000603ec07e831908ae01ec0738092804301ec00c80e7001a000c01080e100521164231802b0eaa030c051809280572b8427280c3061900a60558021814a000a00cc003026e04d466b80191b3e000c54780c3018a03ec010802902b6026a010c455096d00660018135005600640148137018a02c40618cd7010603840fc84b7067200bc15282a7013a0082017c02f020e3002010c003026e031409a802b0106038419c80c3096e00a40fc8ced1b3e05a4017880c801b000c033807a801701ec0018067006600342bb800300f600840718ced19ae04dc09a80c500560c6419882ad01da002c024403380f60394010c00d0aee129c04f400d8aee000c03d800d01ce021c09b80c3018a0a9405584b7004100b619a83370056031409c4021819e026a006c07b001a038c24f808b12190036001857719ae02a415281cb0135000e010800d000621fc44b808f01522424253804512210086045802d00f6039c01080230066015443780f3112100b606f80d7005a022c03d80e7004100b6026806114d6008a006c00300f60034073803f005a011c03080d7009a013c6388020809f029c04c8c5b0c1230fc5318072808f000c006803f005a01ec073802103721044315860b008e21bc4498c5b1121011e03d80e7004206e42088629187e16ac011403f8006003401f802d80f6238c43f80e7005900fe03d800d01ce008c1fd803380c2008444988df00ae21ea006c003001a022c00ec897121601b4011808f009e0ab4432400d800601ec0068003011a004c00183b5011621fc44b80d51011006e0db80f88023324c437400d81ce047403a81051645000e03d80e3004201ec0718011023a000c00d8b1101ca02a4006801d00c600cc59d8059113100ce03d80e5191e2cb401382a50249007609480610572008a006c01b00f6038c00180e5022a004408e8b39001a03fc590401b80f6038c0088074801b0044006400380f6038c008807500f6038c008811d01ca007403d80e3002204740018b3901ca047c19b80ae800701ec00880e3023a03940058047003a28fc001807b01c60044005811d01ca0074057400b869a002c15c8113007e025c06b401180f6038c07280330aca1ba40408af5020601fc3768417031e0e3c05980ff055a) (q (ReplayFast.packedGroup 3 0x8c06f8003054a042a001c4fd01ae14ac34485bb1806004a000c02300060b740058001000a0024003800d113202f400d400d9122008c28f82dd08f6129c14384c709f2003c0d0400785ba0b44011847b000e2272004c0010016000c002802308f6002444d83c5003e042c1528856801300040058003000a224405a80bd1132009c2538059006a0ab43fe400580460b7415c800505aa017c2ee40058572098c28f813b08f602e402284a7001a002411a8199057213f42958a5b0d121a2c0028c850b7617241ff85a50d6600c45c24009857207046f0805d038a1a2434585bb0b92190c3598b85007a03a40f180bf0b32) (ReplayFast.packedGroup 1 0x230002013443784f30d120b74066400185ba008c28f800101ae037c13184fd000601dc25586af01a20a1c153810a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19740 : (runProg 6 (evenMask 217) (s19740,get4 s19740 0) p19740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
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
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h55 h56 h64 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s19740 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4909 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1034,(R (R Z5801 u107 107) u127 127),Z1034,Z1034⟩,⟨Z2425,(R (R Z7740 u28 28) u55 55),Z2425,Z2425⟩,Z3663⟩,⟨⟨(R Z192 u84 84),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1439,(R Z6796 u28 28),Z1439,Z1439⟩,(R u56 Z2672 56),Z3878⟩,⟨⟨(R u65 Z431 65),(R (R Z5167 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1714,Z7007,Z1714,Z1714⟩,(R u57 Z3033 57),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z657,(R Z5426 u91 91),Z657,Z657⟩,⟨(R u40 Z1928 40),(R Z7298 u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3443,Z4486⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4947 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z6363 u28 28),Z1105,Z1105⟩,⟨(R u57 Z2518 57),Z7794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨Z296,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z296,Z296⟩,⟨(R Z1499 u125 125),(R (R Z6844 u28 28) u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u62 Z2777 62),Z3983⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1770,(R Z7070 u80 80),Z1770,Z1770⟩,(R u62 (R u57 Z3129 57) 62),Z4203⟩,⟨⟨(R u7 Z722 7),(R (R Z5473 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2018 71),(R Z7437 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3500,Z4650⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5016 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z6740,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2607 u118 118) u122 122),Z3786⟩,⟨⟨(R u71 Z329 71),(R (R Z5121 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1574,Z6889,Z1574,Z1574⟩,(R u56 (R u40 Z2897 40) 56),Z4055⟩,⟨⟨Z551,(R Z5312 u127 127),Z551,Z551⟩,⟨Z1822,(R Z7134 u28 28),Z1822,Z1822⟩,Z3335,(R Z4306 u90 90)⟩,⟨⟨Z784,(R (R Z5550 u106 106) u127 127),Z784,Z784⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7522 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3569,(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6764 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2647,Z3840⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6934 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2962 121),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z596,(R (R Z5372 u90 90) u127 127),Z596,Z596⟩,⟨Z1860,Z7206,Z1860,Z1860⟩,Z3385,(R Z4383 u106 106)⟩,⟨⟨Z882,(R Z5667 u106 106),Z882,Z882⟩,⟨(R (R Z2292 u106 106) u107 107),Z7652,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,Z3616,(R (R Z4798 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4914 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1073 u117 117),(R Z5846 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7750 u28 28) u44 44),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3707⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6810,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,Z2694,Z3882⟩,⟨⟨Z452,(R (R Z5172 u20 20) u84 84),Z452,Z452⟩,⟨Z1734,(R Z7021 u55 55),Z1734,Z1734⟩,(R (R Z3092 u44 44) u64 64),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨Z683,(R (R Z5434 u91 91) u107 107),Z683,Z683⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7325,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3452,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4957 u91 91) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1119 94),Z6713,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2535 121),(R Z7822 u55 55),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩,⟨⟨(R u7 Z316 7),(R (R Z5107 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6856,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u62 (R u56 Z2786 56) 62),Z3995⟩,⟨⟨Z503,(R (R Z5213 u91 91) u107 107),Z503,Z503⟩,⟨Z1788,(R (R Z7078 u44 44) u80 80),Z1788,Z1788⟩,(R (R Z3232 u55 55) u64 64),Z4226⟩,⟨⟨(R u71 Z745 71),(R Z5486 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z7449 u28 28) u44 44) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3517,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5030,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6748,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2612 u118 118) u122 122),Z3805⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1603 u127 127),Z6893,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z2940 57),Z4067⟩,⟨⟨Z574,(R (R (R Z5318 u90 90) u91 91) u107 107),Z574,Z574⟩,⟨(R u40 Z1830 40),(R Z7141 u44 44),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z3352,(R Z4318 u91 91)⟩,⟨⟨(R u1 Z823 1),(R (R Z5583 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2200,Z7537,Z2200,Z2200⟩,Z3575,(R (R (R Z4759 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5069 u20 20) u84 84) u117 117),Z141,Z141⟩,⟨(R u57 Z1245 57),Z6773,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2656,Z3860⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1669 1),(R Z6949 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨Z609,(R (R (R Z5381 u90 90) u106 106) u127 127),Z609,Z609⟩,⟨(R Z1867 u104 104),(R Z7250 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3412,(R Z4407 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5680,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2332,(R (R Z7684 u44 44) u55 55),Z2332,Z2332⟩,Z3621,(R Z4828 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4919 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z6005,Z1077,Z1077⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7763 u28 28) u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1469 u30 30),Z6821,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2715 u84 84) u120 120),Z3886⟩,⟨⟨Z460,(R (R (R Z5177 u20 20) u84 84) u127 127),Z460,Z460⟩,⟨Z1750,(R Z7043 u28 28),Z1750,Z1750⟩,Z3105,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z705,(R (R Z5442 u91 91) u127 127),Z705,Z705⟩,⟨Z1977,Z7370,Z1977,Z1977⟩,Z3469,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4962 u91 91) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z6718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2548 121),Z7830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1553,Z6867,Z1553,Z1553⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4014 u107 107)⟩,⟨⟨Z519,Z5245,Z519,Z519⟩,⟨(R Z1813 u107 107),Z7088,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3318,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u71 Z751 71),Z5510,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z2052 40),(R Z7472 u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3534,Z4738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5037,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1191 56),Z6752,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R Z2634 u55 55),Z3826⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5132 u20 20) u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1614,Z6898,Z1614,Z1614⟩,(R u57 Z2945 57),(R Z4086 u107 107)⟩,⟨⟨Z582,(R Z5327 u90 90),Z582,Z582⟩,⟨Z1846,Z7156,Z1846,Z1846⟩,Z3359,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5624 u107 107) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2210 u44 44),(R Z7589 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3594,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5074 u20 20) u84 84) u90 90),Z163,Z163⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6783 u28 28) u80 80),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2661,Z3864⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z6973,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3019 57),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z632,(R Z5395 u90 90),Z632,Z632⟩,⟨Z1894,(R Z7261 u44 44),Z1894,Z1894⟩,Z3424,(R Z4431 u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z5713 u106 106) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7699,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3641,(R (R Z4867 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4939 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),(R Z6131 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7774,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3719⟩,⟨⟨Z270,(R (R (R Z5096 u20 20) u84 84) u91 91),Z270,Z270⟩,⟨(R u94 Z1475 94),(R Z6839 u28 28),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R Z2741 u55 55),(R Z3939 u107 107)⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5182 u20 20) u84 84) u127 127),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1762 u106 106),Z7056,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z3119 u122 122) u128 128),(R Z4192 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),(R Z7404 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3488,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4983,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z6724,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2582,Z3780⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1560,Z6885,Z1560,Z1560⟩,(R (R Z2877 u117 117) u127 127),Z4042⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5299 u117 117),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1817 u107 107),(R Z7128 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3326,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z777,Z5527,Z777,Z777⟩,⟨(R u57 Z2095 57),Z7503,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3563,(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5059 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6757,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2643,Z3833⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1633 94),Z6920,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R u121 Z2955 121),Z4114⟩,⟨⟨Z592,(R Z5344 u90 90),Z592,Z592⟩,⟨Z1853,(R (R Z7192 u28 28) u80 80),Z1853,Z1853⟩,Z3376,(R Z4362 u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5634 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2287,(R Z7594 u28 28),Z2287,Z2287⟩,Z3611,Z4776⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1355,(R (R Z6789 u44 44) u80 80),Z1355,Z1355⟩,Z2665,Z3874⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),(R Z6993 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3029 57),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨Z651,(R Z5420 u91 91),Z651,Z651⟩,⟨(R Z1921 u117 117),(R (R Z7289 u44 44) u55 55),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3433,Z4447⟩,⟨⟨(R Z966 u84 84),(R (R Z5782 u106 106) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2404,(R Z7733 u28 28),Z2404,Z2404⟩,Z3647,(R (R Z4904 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,Z5817,Z1044,Z1044⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7741 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6807,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,(R u56 Z2677 56),Z3879⟩,⟨⟨Z436,(R (R (R Z5168 u20 20) u84 84) u117 117),Z436,Z436⟩,⟨Z1723,(R Z7008 u55 55),Z1723,Z1723⟩,(R u57 Z3034 57),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z663,(R (R Z5427 u91 91) u117 117),Z663,Z663⟩,⟨(R u40 Z1937 40),(R Z7300 u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3445,Z4490⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4951 u90 90) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z6409 u28 28),Z1108,Z1108⟩,⟨(R u57 Z2521 57),Z7797,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3741⟩,⟨⟨(R u7 Z306 7),(R (R Z5102 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6846 u28 28),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u62 Z2780 62),(R Z3986 u90 90)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1773,(R (R Z7072 u28 28) u80 80),Z1773,Z1773⟩,(R u62 (R u57 Z3130 57) 62),(R Z4214 u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z5474 u91 91) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2019 71),(R (R Z7443 u55 55) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3501,Z4654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5020 u106 106) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z6741,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2608 u118 118) u122 122),Z3787⟩,⟨⟨(R u71 Z330 71),(R (R Z5122 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1600 u91 91),Z6890,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R u56 (R Z2900 u55 55) 56) u64 64),Z4056⟩,⟨⟨Z557,(R (R Z5313 u90 90) u91 91),Z557,Z557⟩,⟨(R u40 Z1824 40),(R Z7135 u28 28),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z3337,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z811,(R (R Z5558 u107 107) u127 127),Z811,Z811⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7524 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3570,(R (R Z4756 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5065 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6769 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2649,Z3854⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1663 1),(R (R Z6936 u28 28) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z597 u80 80),(R (R Z5374 u90 90) u106 106),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1864,(R Z7217 u28 28),Z1864,Z1864⟩,Z3386,(R Z4384 u106 106)⟩,⟨⟨(R Z887 u20 20),(R Z5672 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2295,Z7653,Z2295,Z2295⟩,Z3617,(R Z4800 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4915 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1074 u117 117),(R Z5856 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7751 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3708⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6811,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2695,Z3883⟩,⟨⟨Z453,(R (R Z5173 u20 20) u84 84),Z453,Z453⟩,⟨Z1735,(R Z7035 u55 55),Z1735,Z1735⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u94 Z684 94),(R Z5438 u91 91),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7336,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3455,(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4958 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1125 u118 118),Z6714,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2541 121),(R Z7827 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨(R u7 Z317 7),(R (R Z5108 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6861,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u62 (R u56 Z2787 56) 62),Z3999⟩,⟨⟨Z514,(R Z5214 u91 91),Z514,Z514⟩,⟨Z1790,(R Z7080 u80 80),Z1790,Z1790⟩,(R (R Z3233 u55 55) u64 64),Z4227⟩,⟨⟨(R u71 Z746 71),(R (R Z5502 u91 91) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z7454 u80 80),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,Z3524,(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5031,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z6749 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2613,Z3806⟩,⟨⟨Z334,(R (R (R Z5128 u20 20) u84 84) u106 106),Z334,Z334⟩,⟨(R (R Z1604 u91 91) u127 127),Z6894,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u57 Z2941 57),Z4075⟩,⟨⟨Z576,(R (R Z5319 u90 90) u91 91),Z576,Z576⟩,⟨(R u40 Z1831 40),Z7143,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3353,(R Z4319 u91 91)⟩,⟨⟨(R u1 Z827 1),(R Z5586 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2204,(R Z7568 u28 28),Z2204,Z2204⟩,Z3589,(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,(R (R Z5071 u20 20) u84 84),Z156,Z156⟩,⟨(R u57 Z1248 57),(R Z6779 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2657,Z3861⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z6950,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z620,(R (R Z5382 u90 90) u107 107),Z620,Z620⟩,⟨(R Z1869 u104 104),(R (R Z7253 u28 28) u44 44),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3413,(R Z4419 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5686 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2336,(R Z7688 u28 28),Z2336,Z2336⟩,Z3632,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z6007,Z1079,Z1079⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z7765 u28 28) u44 44) u55 55),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3715⟩,⟨⟨Z247,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z247,Z247⟩,⟨(R Z1470 u30 30),(R Z6829 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2717 u84 84) u120 120),Z3895⟩,⟨⟨Z461,(R (R Z5178 u20 20) u84 84),Z461,Z461⟩,⟨Z1754,Z7046,Z1754,Z1754⟩,Z3107,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z5449 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7377,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3470,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4965 u91 91) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),Z6720,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2560,(R Z7832 u55 55),Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u71 Z321 71),(R (R Z5113 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1554,(R Z6878 u44 44),Z1554,Z1554⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4020⟩,⟨⟨(R Z541 u107 107),Z5286,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1814,(R Z7097 u28 28),Z1814,Z1814⟩,Z3319,(R Z4259 u90 90)⟩,⟨⟨Z770,(R Z5512 u107 107),Z770,Z770⟩,⟨Z2083,(R Z7491 u28 28),Z2083,Z2083⟩,Z3545,Z4743⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5050 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1197 56),Z6753,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R Z2635 u55 55),Z3827⟩,⟨⟨(R u7 Z339 7),(R (R Z5133 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6899,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),Z4094⟩,⟨⟨Z586,(R Z5335 u90 90),Z586,Z586⟩,⟨Z1847,Z7175,Z1847,Z1847⟩,Z3372,(R (R Z4335 u91 91) u107 107)⟩,⟨⟨(R u65 Z851 65),Z5626,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2212 u44 44),(R Z7590 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3595,(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1312 u28 28),(R Z6785 u80 80),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2662,Z3866⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z6982 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3020 57),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z644,(R (R Z5411 u90 90) u127 127),Z644,Z644⟩,⟨Z1899,Z7263,Z1899,Z1899⟩,Z3425,(R Z4434 u107 107)⟩,⟨⟨(R Z942 u20 20),(R (R Z5753 u106 106) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7703,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3642,(R Z4868 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4942 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z6155 u44 44),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7780,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3722⟩,⟨⟨Z293,(R (R (R Z5097 u20 20) u84 84) u91 91),Z293,Z293⟩,⟨(R u94 Z1476 94),(R Z6840 u28 28),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R Z2743 u55 55),Z3974⟩,⟨⟨(R Z488 u106 106),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1763 u106 106),(R Z7058 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z3120 u122 122) u128 128),(R Z4195 u91 91)⟩,⟨⟨(R u7 Z716 7),(R (R Z5465 u91 91) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1992 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3489,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4991,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z6728,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2586,Z3782⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1562,(R Z6886 u80 80),Z1562,Z1562⟩,(R u56 (R u40 Z2890 40) 56),Z4043⟩,⟨⟨Z546,Z5301,Z546,Z546⟩,⟨Z1818,(R Z7129 u28 28),Z1818,Z1818⟩,Z3327,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z779,(R Z5541 u127 127),Z779,Z779⟩,⟨(R u121 Z2126 121),(R Z7512 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3564,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5060 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6758,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2644,Z3835⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u94 Z1634 94),(R Z6922 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2956 121),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R Z593 u80 80),(R (R Z5351 u90 90) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1854,(R Z7195 u80 80),Z1854,Z1854⟩,Z3380,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨Z859,(R Z5646 u127 127),Z859,Z859⟩,⟨Z2288,(R Z7595 u28 28),Z2288,Z2288⟩,Z3613,(R (R Z4784 u90 90) u91 91)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z189,Z189⟩,⟨Z1358,(R Z6790 u80 80),Z1358,Z1358⟩,Z2666,Z3875⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),(R Z6995 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3030 57),(R (R (R Z4151 u20 20) u84 84) u106 106)⟩,⟨⟨Z652,(R (R Z5421 u91 91) u106 106),Z652,Z652⟩,⟨(R Z1923 u117 117),(R Z7294 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3437,(R Z4455 u117 117)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5785 u106 106) u117 117) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2407,(R Z7734 u28 28),Z2407,Z2407⟩,Z3649,(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1070,Z5823,Z1070,Z1070⟩,⟨(R Z2449 u107 107),(R Z7742 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3691⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6808 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R u56 Z2678 56),Z3880⟩,⟨⟨Z440,(R (R Z5170 u20 20) u84 84),Z440,Z440⟩,⟨Z1726,Z7009,Z1726,Z1726⟩,(R u121 Z3046 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5429 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u40 Z1940 40),Z7313,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3446,Z4494⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4952 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1110 94),(R Z6411 u28 28),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2522 57),(R Z7799 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3756⟩,⟨⟨(R u7 Z314 7),(R (R Z5103 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6848,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u62 Z2781 62),(R Z3988 u90 90)⟩,⟨⟨Z493,(R Z5200 u90 90),Z493,Z493⟩,⟨Z1779,(R Z7073 u80 80),Z1779,Z1779⟩,(R u62 (R u57 Z3131 57) 62),(R Z4216 u106 106)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2021 71),(R (R Z7444 u28 28) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3503,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5024 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z6744 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2610 u122 122),Z3789⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6891 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u57 Z2935 57),(R Z4059 u90 90)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5314 u90 90) u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u40 Z1825 40),(R (R Z7136 u28 28) u55 55),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3341,(R Z4315 u91 91)⟩,⟨⟨(R u1 Z814 1),Z5560,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2161 u46 46),Z7531,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3572,(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5066 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z6771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2651,Z3858⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u1 Z1666 1),(R Z6937 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R Z598 u80 80),(R (R Z5376 u90 90) u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1865 u104 104),(R Z7244 u44 44),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3388,(R Z4387 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5673 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),Z7654,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3619,(R (R Z4803 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4916 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u117 117),(R Z5858 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2454,(R Z7752 u28 28),Z2454,Z2454⟩,Z3710⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,Z6812,Z1447,Z1447⟩,Z2700,Z3884⟩,⟨⟨Z456,(R (R (R Z5174 u20 20) u84 84) u117 117),Z456,Z456⟩,⟨Z1741,Z7037,Z1741,Z1741⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u94 Z686 94),(R (R Z5439 u91 91) u117 117),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7340,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3456,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4959 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z6715,Z1129,Z1129⟩,⟨(R u121 Z2542 121),(R Z7828 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨(R u71 Z318 71),(R (R Z5109 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6865 u44 44),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u62 Z2789 62),Z4002⟩,⟨⟨Z515,Z5236,Z515,Z515⟩,⟨Z1791,(R Z7085 u28 28),Z1791,Z1791⟩,(R Z3234 u64 64),Z4231⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z7459 u80 80),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3527,(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5032 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),Z6750,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2616,Z3809⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6895,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u57 Z2943 57),(R Z4082 u106 106)⟩,⟨⟨Z580,(R (R Z5322 u90 90) u91 91),Z580,Z580⟩,⟨Z1834,Z7145,Z1834,Z1834⟩,Z3355,(R Z4322 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5607 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,(R Z7578 u28 28),Z2207,Z2207⟩,Z3591,(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5072 u20 20) u84 84) u127 127),Z159,Z159⟩,⟨(R u57 Z1250 57),(R Z6780 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2658,Z3862⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1675 1),(R Z6961 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z621,(R (R Z5385 u90 90) u107 107),Z621,Z621⟩,⟨Z1871,(R Z7255 u28 28),Z1871,Z1871⟩,Z3415,Z4423⟩,⟨⟨Z935,(R Z5692 u127 127),Z935,Z935⟩,⟨Z2339,(R (R Z7693 u28 28) u44 44),Z2339,Z2339⟩,Z3633,(R Z4860 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4929,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z6029,Z1082,Z1082⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7766 u28 28),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3716⟩,⟨⟨Z268,(R (R (R Z5094 u20 20) u84 84) u91 91),Z268,Z268⟩,⟨(R Z1471 u30 30),Z6831,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z462,(R (R (R Z5179 u20 20) u84 84) u117 117),Z462,Z462⟩,⟨Z1757,(R Z7049 u44 44),Z1757,Z1757⟩,Z3117,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5460 u91 91) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7379 u44 44),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3471,(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4971,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z6721 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2576,(R (R Z7839 u44 44) u55 55),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1557,Z6881,Z1557,Z1557⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4022⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z5287,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1815 u107 107),Z7100,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3321,(R Z4263 u90 90)⟩,⟨⟨Z771,Z5516,Z771,Z771⟩,⟨(R u57 Z2086 57),Z7501,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3547,Z4746⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R Z6754 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2640,Z3829⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6900 u55 55),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),Z4099⟩,⟨⟨Z587,(R (R Z5339 u90 90) u127 127),Z587,Z587⟩,⟨Z1848,Z7181,Z1848,Z1848⟩,Z3373,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u65 Z853 65),Z5627,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2285,(R Z7591 u28 28),Z2285,Z2285⟩,Z3596,(R (R (R Z4767 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6786 u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2663,Z3868⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),Z6983,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3021 57),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z646,(R (R (R Z5414 u90 90) u117 117) u127 127),Z646,Z646⟩,⟨Z1919,Z7276,Z1919,Z1919⟩,Z3427,(R Z4435 u107 107)⟩,⟨⟨Z943,(R (R Z5756 u106 106) u107 107),Z943,Z943⟩,⟨Z2401,(R Z7714 u44 44),Z2401,Z2401⟩,Z3644,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4944 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z6321 u80 80),Z1103,Z1103⟩,⟨(R u57 Z2509 57),(R Z7792 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨Z294,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z294,Z294⟩,⟨(R u94 Z1481 94),(R Z6841 u28 28),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2744,Z3976⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1765,Z7059,Z1765,Z1765⟩,(R (R Z3123 u122 122) u128 128),(R Z4196 u91 91)⟩,⟨⟨(R u7 Z719 7),(R (R Z5468 u91 91) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),(R Z7416 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3495,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5013 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R Z6733 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2589,Z3783⟩,⟨⟨(R u71 Z327 71),(R (R Z5119 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1564,Z6887,Z1564,Z1564⟩,(R u56 Z2891 56),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z547,(R Z5303 u117 117),Z547,Z547⟩,⟨(R u40 Z1819 40),(R Z7130 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3328,(R Z4284 u90 90)⟩,⟨⟨Z780,(R Z5543 u106 106),Z780,Z780⟩,⟨(R u121 Z2128 121),Z7513,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3566,(R (R (R Z4753 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5061 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1232 u120 120),(R Z6760 u44 44),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2645,Z3837⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1637,Z6923,Z1637,Z1637⟩,(R u121 Z2957 121),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R Z594 u80 80),(R (R Z5363 u90 90) u106 106),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1858,(R (R Z7198 u44 44) u80 80),Z1858,Z1858⟩,Z3382,Z4371⟩,⟨⟨Z864,(R Z5652 u127 127),Z864,Z864⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z7596 u28 28) u55 55),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3614,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1363 u28 28),(R Z6791 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u56 Z2667 56),Z3876⟩,⟨⟨(R u65 Z428 65),(R (R Z5165 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1704 65),Z7001,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3031 57),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z653,(R (R Z5422 u91 91) u107 107),Z653,Z653⟩,⟨Z1924,(R Z7295 u80 80),Z1924,Z1924⟩,Z3439,(R Z4467 u127 127)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5789 u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2413,(R (R Z7737 u28 28) u44 44),Z2413,Z2413⟩,Z3651,(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4913 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5843 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7744 u28 28) u44 44),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3696⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6809,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,(R u56 Z2683 56),Z3881⟩,⟨⟨Z450,(R (R (R Z5171 u20 20) u84 84) u127 127),Z450,Z450⟩,⟨Z1729,(R Z7018 u44 44),Z1729,Z1729⟩,Z3071,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5432 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1957,(R Z7322 u28 28),Z1957,Z1957⟩,Z3449,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4956 u91 91) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z6593,Z1114,Z1114⟩,⟨(R u57 Z2525 57),(R Z7813 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3757⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6849,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u62 (R u56 Z2783 56) 62),(R Z3990 u91 91)⟩,⟨⟨Z500,(R Z5208 u91 91),Z500,Z500⟩,⟨Z1787,(R Z7075 u80 80),Z1787,Z1787⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4219 u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5481 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R (R Z7446 u28 28) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3505,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5029,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z6747 u55 55),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2611 u118 118) u122 122),Z3801⟩,⟨⟨(R u71 Z332 71),(R (R Z5125 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6892,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R u57 Z2939 57),(R Z4060 u90 90)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1828,Z7137,Z1828,Z1828⟩,Z3351,(R Z4316 u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z5580 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7532,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3574,(R (R (R Z4758 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5068 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1244 57),Z6772,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2652,Z3859⟩,⟨⟨Z387,(R (R (R Z5152 u20 20) u84 84) u106 106),Z387,Z387⟩,⟨(R u1 Z1668 1),(R Z6939 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨Z599,(R (R Z5377 u90 90) u106 106),Z599,Z599⟩,⟨(R Z1866 u104 104),(R Z7248 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3390,Z4399⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5679 u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z7657,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3620,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5991 u28 28),Z1076,Z1076⟩,⟨(R u40 Z2463 40),(R (R Z7753 u28 28) u55 55),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3712⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,(R Z6819 u28 28),Z1461,Z1461⟩,Z2706,Z3885⟩,⟨⟨Z459,(R (R Z5176 u20 20) u84 84),Z459,Z459⟩,⟨Z1744,Z7041,Z1744,Z1744⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5441 u91 91),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z7369 u55 55),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3458,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4961 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),(R Z6716 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2547 121),(R (R Z7829 u44 44) u55 55),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R u71 Z319 71),(R (R Z5110 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z6866,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,(R u62 Z2790 62),(R Z4012 u106 106)⟩,⟨⟨Z518,Z5239,Z518,Z518⟩,⟨Z1797,Z7086,Z1797,Z1797⟩,Z3317,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5508 u91 91) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z7461 u80 80),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3531,(R Z4736 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5034,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6751,Z1182,Z1182⟩,Z2623,Z3823⟩,⟨⟨(R u7 Z336 7),(R (R Z5131 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1606,(R Z6897 u44 44),Z1606,Z1606⟩,(R u57 Z2944 57),(R Z4084 u106 106)⟩,⟨⟨Z581,(R (R (R Z5326 u90 90) u91 91) u127 127),Z581,Z581⟩,⟨(R u40 Z1837 40),(R Z7154 u44 44),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z3357,(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R u65 Z843 65),(R Z5617 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2209,(R Z7588 u28 28),Z2209,Z2209⟩,Z3593,(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6782 u80 80),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2660,Z3863⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1680,(R Z6972 u28 28),Z1680,Z1680⟩,Z3018,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z625,(R Z5392 u90 90),Z625,Z625⟩,⟨Z1893,Z7257,Z1893,Z1893⟩,Z3422,(R Z4430 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5701 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7696 u28 28) u55 55),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635,(R Z4863 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4937 u90 90) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z6031,Z1088,Z1088⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z7768 u28 28) u55 55),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3718⟩,⟨⟨Z269,(R (R (R Z5095 u20 20) u84 84) u91 91),Z269,Z269⟩,⟨(R Z1472 u30 30),Z6833,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2740 u55 55),Z3931⟩,⟨⟨Z477,(R (R Z5181 u20 20) u84 84),Z477,Z477⟩,⟨(R Z1760 u106 106),Z7055,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z3118 u122 122) u128 128),(R Z4191 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5463 u91 91) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7396 u55 55),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3472,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4981 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z6723,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2581,(R (R Z7851 u44 44) u55 55),Z2581,Z2581⟩,Z3778⟩,⟨⟨(R u71 Z324 71),(R (R Z5115 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1558,Z6884,Z1558,Z1558⟩,(R (R Z2876 u120 120) u127 127),Z4030⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z5290,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1816 u107 107),Z7111,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3325,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z774,Z5519,Z774,Z774⟩,⟨(R u57 Z2089 57),(R Z7502 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3550,(R Z4750 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5058 u20 20) u84 84) u91 91),Z88,Z88⟩,⟨(R Z1229 u84 84),Z6756,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2642,Z3830⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5136 u20 20) u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6916 u55 55),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2948 57),(R Z4107 u117 117)⟩,⟨⟨Z588,(R (R Z5342 u90 90) u106 106),Z588,Z588⟩,⟨Z1852,(R Z7189 u80 80),Z1852,Z1852⟩,Z3375,(R Z4342 u91 91)⟩,⟨⟨(R u65 Z854 65),Z5630,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2286,(R (R Z7593 u28 28) u44 44),Z2286,Z2286⟩,Z3609,Z4773⟩⟩,⟨⟨⟨Z180,(R (R (R Z5077 u20 20) u84 84) u90 90),Z180,Z180⟩,⟨Z1353,(R Z6787 u80 80),Z1353,Z1353⟩,Z2664,Z3873⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),(R Z6992 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3022 57),(R (R Z4143 u20 20) u84 84)⟩,⟨⟨Z647,(R Z5418 u91 91),Z647,Z647⟩,⟨(R Z1920 u117 117),(R Z7287 u44 44),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3428,Z4443⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5764 u106 106) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2402,(R (R Z7729 u44 44) u55 55),Z2402,Z2402⟩,Z3645,(R Z4897 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4945 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1104 94),(R Z6323 u80 80),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2512 57),(R (R Z7793 u44 44) u55 55),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨Z295,(R (R (R Z5100 u20 20) u84 84) u91 91),Z295,Z295⟩,⟨Z1487,(R Z6842 u28 28),Z1487,Z1487⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1767,Z7061,Z1767,Z1767⟩,(R u62 (R u57 Z3125 57) 62),Z4199⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2016 71),(R Z7427 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5014 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z6738 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2602,Z3784⟩,⟨⟨(R u71 Z328 71),(R (R Z5120 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1566,Z6888,Z1566,Z1566⟩,(R u56 (R u40 Z2894 40) 56),(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z548,(R Z5308 u117 117),Z548,Z548⟩,⟨Z1821,(R (R Z7133 u28 28) u44 44),Z1821,Z1821⟩,Z3333,(R Z4294 u90 90)⟩,⟨⟨Z783,(R Z5546 u106 106),Z783,Z783⟩,⟨Z2145,(R Z7518 u44 44),Z2145,Z2145⟩,Z3568,(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6762,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2646,Z3839⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1643 94),Z6925,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2961 121),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z595 u80 80),(R (R Z5364 u90 90) u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1859,(R Z7199 u80 80),Z1859,Z1859⟩,Z3384,Z4375⟩,⟨⟨Z873,Z5656,Z873,Z873⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z7633 u28 28),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3615,(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1364 u28 28),(R (R Z6792 u55 55) u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u56 Z2671 56),Z3877⟩,⟨⟨(R u65 Z430 65),(R (R Z5166 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z7003,Z1712,Z1712⟩,(R u57 Z3032 57),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5423 u91 91),Z654,Z654⟩,⟨(R u40 Z1925 40),(R (R Z7297 u28 28) u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3441,(R Z4478 u107 107)⟩,⟨⟨Z1032,(R (R Z5792 u107 107) u117 117),Z1032,Z1032⟩,⟨Z2418,(R Z7739 u28 28),Z2418,Z2418⟩,Z3661,(R (R Z4908 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19740 ok19740)
